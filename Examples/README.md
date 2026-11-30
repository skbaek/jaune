# Execution examples

These examples use this checkout's Jaune revision, Lean toolchain and Mathlib
dependency. `Examples` is a default Lake library outside the production import
closure; an ordinary `lake build` compiles it alongside Jaune.

## Symbolic instructions and composition

[Execution.lean](Execution.lean) imports `Jaune.SymbolicPush` and `Jaune.FrameRun.Adequacy`. Its operands,
call context, world, substate and trail are variables. It proves decoding and complete
raw-frame execution of `PUSH1 a; PUSH1 b; STOP`, starting with six gas and an empty
stack. The result has the two operand words on its stack, zero gas and unchanged
world, substate and trail. `interpreter` connects the constructed run to total
`Jaune.Frame.run` through adequacy.

The reusable `Jaune.SymbolicPush` rules describe success, insufficient gas and
stack overflow. Success requires enough gas and fewer than 1024 stack entries.
Out-of-gas leaves the input state; overflow after charging retains the gas charge
in the halted state. `prepend` puts a decoded PUSH in front of an existing run.
These are direct-frame statements, not transaction validation or settlement
claims. The bytecode example uses PUSH1; it does not establish support for every
instruction or fork-specific opcode.

The `Jaune.FrameRun.Basic` module owns the canonical run type `Jaune.Frame.Run`, and
`Jaune.FrameRun.Adequacy` its adequacy theorem `Jaune.Frame.run_iff`; importing a
Blanc package is unnecessary. `Jaune.FrameRun.Order`, `Jaune.FrameRun.SettlementViews` and
`Jaune.FrameRun.Views` expose sub-run order, settlement and occurrence support
respectively. Compiler and contract-specific APIs remain in Blanc.

## Arithmetic and composition by inversion

[Arithmetic.lean](Arithmetic.lean) imports `Jaune.SymbolicArithmetic` and
`Jaune.FrameRun.Adequacy` and runs `PUSH1 a; PUSH1 b; ADD; STOP` from gas `g` and an
incoming stack `s`, both variables. The premises are `9 ≤ g` and
`s.length < 1023`; `concrete` discharges them at `g = 9`, `s = []`. It is a
completed raw frame ending at `STOP`, not a settled message. The final stack is
`(b + a) :: s` with value `a.toNat + b.toNat` (`ADD` wraps modulo `2 ^ 256`,
which two bytes never reach), and `final_gas` is `g - 9`.

`result` is the composition step: it takes an arbitrary whole `Jaune.Frame.Run`
from the start state and inverts it one continuing step at a time (`next`), then
settles the `STOP` with the example's own `halt_inv`, so every run has the stated
outcome. `interpreter` reads the total `Jaune.Frame.run` result through adequacy.

`Jaune.SymbolicArithmetic` covers `ADD`, `SUB` and `MUL` (the `Op` family) with a
success rule, an out-of-gas rule and a stack-underflow rule, plus `prepend` for
composing a decoded instruction with a continuation. Other binary opcodes are
not family members. Two `#guard_msgs` checks keep the build red if the `ADD`
rule applied to `DIV`, or a gas premise
one short (both at the end of the file), ever elaborates.

## Message calls in four parts

[ShapePilot.lean](ShapePilot.lean) runs two message calls with
`TopLevel.run`. A Prague caller CALLs a child
that writes storage and a log and then reverts with the byte `0xAA`; the caller
receives the byte and keeps neither the slot nor the log. An Amsterdam caller
CREATEs a child whose code deposit runs out of gas; the caller keeps its
incremented nonce and the warmed new address, loses the deployment and is
refunded the new account's state gas. Two `#guard` checks pin these
observations. The theorems `call_return_survival` and `create_return_survival`
derive the caller's state after each failed child from the `resume` lemmas, at
any spawn a top-level frame's run reaches, without unfolding a concrete state.

## Transaction entry

The separate [transfer-blockchain fixture](../scripts/t8n/cases/transfer-blockchain)
contains complete checked-in inputs: `case.json` selects **Prague**, chain ID 1,
blockchain mode and reward -1; `env.json` supplies the block environment;
`alloc.json` supplies accounts and code; `txs.json` supplies the signed transaction.
`txs.src.json` documents its reproducible test-key source. That key is fixture data.

After building, run:

```sh
scripts/check-t8n.sh --case transfer-blockchain
```

This enters through the `jaune t8n` transaction interface, including system
operations and transaction accounting. It transfers one wei to address `0x100`
and executes its `PUSH1 1; PUSH1 1; SSTORE; STOP` code. The checked expected
allocation gives that account balance 1 and storage slot 1 equal to 1. The expected
result has one successful receipt, no rejected transactions, and gas used
`0xa862` (43106). See [expected allocation](../scripts/t8n/cases/transfer-blockchain/expected/alloc.json)
and [expected result](../scripts/t8n/cases/transfer-blockchain/expected/result.json)
for the complete assertions, including sender, fee recipient and system accounts.

The existing gate checks deterministic output, compares the complete result,
allocation and body against the registered conformance target's goldens, and
verifies their provenance. It applies only the canonicalizations and registered
deviations described in [the corpus guide](../scripts/t8n/README.md). CI already
runs this case as part of `scripts/check-t8n.sh`; this example adds no duplicate
conformance harness and changes no golden. It is finite transaction evidence,
separate from the universally quantified direct-frame proof above.

## Installing as a Git dependency

The external smoke source in [scripts/consumer/Consumer.lean](../scripts/consumer/Consumer.lean)
constructs a complete out-of-gas run and proves its interpreter result.
It imports `Jaune.SymbolicPush` and `Jaune.FrameRun.Adequacy`; it uses neither this example library nor
a Blanc package. A disposable package can be prepared for a published commit:

```sh
python3 scripts/external-consumer.py prepare /tmp/jaune-consumer \
  --url https://github.com/skbaek/jaune.git --revision "$(git rev-parse HEAD)"
cd /tmp/jaune-consumer
lake update
lake exe cache get
lake build
python3 verify-consumer.py verify .
```

Use a fresh destination path. On a coordinated development host, use its admitted
build launcher. The generated package carries this checkout's toolchain and a
Git dependency on the requested commit. Verification checks the manifest URL and
revision, the installed clean checkout, matching toolchains, Git-only dependency
types and the compiled consumer artifact. It rejects a sibling path dependency.

CI prepares the package from a sparse bootstrap checkout, removes that checkout,
then builds and verifies the Git-installed consumer. It disables GitHub artifact
cache restoration and downloads Mathlib's published cache; that is an explicit
cache condition, not a claim that all dependencies compile from source. Local
file-URL mirrors are accepted only for unpublished-candidate rehearsals and do
not establish HTTPS availability or newcomer download cost.
