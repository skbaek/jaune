# What you are trusting

When a Jaune or Blanc theorem says something is true, this document says what
that claim rests on. It is written to be used as a checklist by a reader who
wants to attack the claim, and it tries not to omit anything such a reader
would find on their own.

Every figure below is regenerable. Where a number appears, the command that
produces it appears with it — prefer running the command to trusting the
number, because the command is current and the number is only a snapshot.
Repository identity for any regenerated result is `git rev-parse HEAD` in the
repository whose gate owns it.

This document is the base for both repositories. Each repository audits what
it owns. Jaune audits its own trust surface and the axiom closure of its
canonical execution proof layer (see [The axioms](#the-axioms)). Blanc's
trusted base is this one plus three additions — the pinned Jaune revision,
Blanc's axiom and claim audits over its own results, and Blanc's
imported-source trust gate — which are stated in
[Blanc's README](https://github.com/skbaek/blanc/blob/main/README.md#verification-status)
rather than duplicated here.

## The one-paragraph version

A Jaune or Blanc theorem is checked by the Lean 4 kernel at the pinned
toolchain version, on top of Mathlib at a pinned revision, and depends on the
three standard classical axioms — `propext`, `Classical.choice`, `Quot.sound` —
and nothing else. Nothing in the Jaune library is `@[extern]`, `opaque`,
`partial`, `native_decide`-backed, `bv_decide`-backed, or `sorry`-ed, and there
is no `panic` in its import closure. What the theorems do *not* cover is
the JSON/IO fixture harness (`Main.lean`, outside the
`evaluateFixtureBlockObserved_accepts_iff_of_onChain` block-acceptance
equivalence), the runner-side
and check modules outside the library's import closure, and the question of whether the
theorems state the properties you actually care about. Conformance with the
Ethereum fixture corpora is evidence from testing, not from proof, and this
document keeps that line sharp.

## The kernel and the pins

Trusting a Jaune theorem means trusting:

| | |
|---|---|
| the Lean 4 kernel | the toolchain named in `lean-toolchain` (`leanprover/lean4:v4.37.1` when this was written) |
| Mathlib | the tag required in `lakefile.lean` and the revision `lake-manifest.json` resolves (`v4.37.1`, `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` when this was written) |

The files are the record; the commands below read them.

Trusting a Blanc theorem additionally means trusting the specific Jaune commit
Blanc pins in its `lakefile.lean`, agreeing with its `lake-manifest.json` and
recorded in Blanc's README. Blanc consumes Jaune from Git at that revision,
not from a sibling checkout, so a fresh clone reproduces the build and bumping
Jaune is a reviewed one-line change. That pin moves independently of this
repository, so it is not copied here.

```
cat lean-toolchain
python3 -c "import json;print([(p['name'],p['rev'],p.get('inputRev')) for p in json.load(open('lake-manifest.json'))['packages']])"
```

## The axioms

Axiom auditing follows ownership. Each repository checks the axiom closure of
the results it owns, and neither audit covers the other repository's results.

**Jaune audits its canonical execution proof layer.**
[`scripts/ExecutionAxioms.lean`](scripts/ExecutionAxioms.lean) holds 52
`#expect_axioms` rows. They cover `Jaune.Frame.Run` and its constructors, adequacy
(`Frame.run_iff`), the run order and node views, settlement
lemmas, frame spawn lemmas, the symbolic PUSH and arithmetic rules, and the
observations of the two execution examples. Every row pins exactly
`Classical.choice`, `Quot.sound`, `propext`. A declaration whose closure
differs **in either direction** fails elaboration at its row. Because the
`Assurance` library that holds the rows is a default build target, it also
fails the ordinary `lake build`. The closure is computed by a from-scratch walk
over every reachable constant's type and value and every inductive's
constructors (`Jaune.AxiomAudit.walk` in
[`scripts/AxiomAudit.lean`](scripts/AxiomAudit.lean)). It never calls
`Lean.collectAxioms` or `#print axioms`, which on current Lean can under-report
axioms reached through an imported inductive (lean4#15226).
[`scripts/assurance-manifest.json`](scripts/assurance-manifest.json) records
every row's provenance. That includes the fourteen obligations Blanc pinned
before these declarations moved into Jaune. Thirteen have a row: two under their
former `Blanc.*` names, one re-pointed to `Jaune.Frame.settlementCommits_iff` at
G1, and ten re-pointed at G2b to the statements over `Frame.Run` and the call
context that replaced them. The fourteenth, `benvAfterTransfer_stat`, needs no
row: the value transfer now returns only a world, and `Frame.enter_run_context`
covers entry.
`python3 scripts/check-assurance-manifest.py` runs in CI. It fails when a row
and the manifest disagree, when either loses an entry, or when a public rule of
a symbolic-rule module has no row. Adding, removing or re-pinning a row is a
reviewed decision, never a routine edit; see
[`scripts/GATES.md`](scripts/GATES.md#destination-axiom-audit).

**Execution adequacy and the fixture-to-record bridge (`Jaune/Check/ExecutionAdequacy.lean`).**
Alongside the 52 rows of `scripts/ExecutionAxioms.lean`,
[`Jaune/Check/ExecutionAdequacy.lean`](Jaune/Check/ExecutionAdequacy.lean)
(built by the default `JauneChecks` library and included in `JauneUnionAxioms`)
states twelve `example` equivalences and pins eleven `#expect_axioms` rows,
each to `[Classical.choice, Quot.sound, propext]` (the twelfth, `Frame.run_iff`,
is pinned in `scripts/ExecutionAxioms.lean`):
- *Fixture evaluator (`evaluateFixtureBlockObserved_accepts_iff_of_onChain`):*
  on a decoded fixture block (`decodeFixtureBlockBody`) normalized by
  `rlpToBlock` whose parent is in an `OnChain` `ChainStore`,
  `evaluateFixtureBlockObserved` accepts a child iff `fixtureChainConfig`
  selects a fork, `checkBlockRlpSize` passes, and `BlockChain.runBlock`
  succeeds with that child's `BlockChain` value.
- *Frame and body (`Jaune.Frame.runTop_eq`, `Jaune.Block.runBodyRecorded_final`,
  alongside `Jaune.Frame.run_iff`):* `Frame.run` agrees with `Frame.Run`,
  `Frame.runTop` agrees on its settled result with `enterWith` followed by
  `Frame.run >>= settle`, and `Block.runBodyRecorded` agrees on its final
  prefix with `Block.runBody`.
- *Block and history records (`Jaune.Block.Run.iff`, `Jaune.IsHistory.iff`,
  `Jaune.IsHistory.unique`, `Jaune.History.iff`):* `Block.Run cfg` exists iff
  `BlockChain.runBlock` succeeds, `IsHistory` and `History` exist iff
  `BlockChain.runBlocks` succeeds, and the start state, configuration, and
  block list uniquely determine the records and post-state.
- *Contained frames (`Jaune.Block.Run.executions_run_entered`,
  `Jaune.Block.Run.frames_run_entered`, `Jaune.History.executions_run_entered`,
  `Jaune.History.frames_run_entered`):* every top-level root and inner frame
  inside a `Block.Run` or `History` runs `Frame.run` from an `Entered` state.

`scripts/assurance-manifest.json` registers all eleven rows alongside the 52
destination rows (63 entries total), and `python3 scripts/check-assurance-manifest.py`
verifies them on every push. This bridge connects the executable block
evaluator to proof records; JSON parsing, fixture decoding, store/loop
orchestration, and `IO` in `Main.lean` remain tested rather than proved.

This audit's scope is that proof layer, not the whole library. A Jaune
theorem outside it — `Bytes.sha256_eq_fips`, for example — has no pinned row
here. Its axioms are stated in this document from `#print axioms`, which
lean4#15226 makes advisory. The walker is a metaprogram under `scripts/`,
outside the hygiene and integrity scopes, like the other `scripts/*.lean`
tools.

**Blanc audits its own results, downstream.** Blanc's audit
([`scripts/AxiomCheck.lean`](https://github.com/skbaek/blanc/blob/main/scripts/AxiomCheck.lean),
driven by `scripts/check.sh`) checks Blanc's theorems, and with them whatever
Jaune closure those theorems reach at the Jaune revision Blanc pins. It does not
audit Jaune's library as a whole, and it is not a substitute for Jaune's own
audit. Blanc keeps its downstream claim and axiom checks.

Every audited Blanc row carries its **own pinned expected axiom set**, and a
theorem's axiom closure must equal that set *exactly*, order-insensitively. An
unexpected axiom fails the gate, and so does a missing one: dependency-closure
changes in either direction are reviewable, including the no-axiom
trivialization direction. Neither repository's axiom signal pins a theorem
statement, and it does not by itself prevent a weaker or vacuous statement.
Blanc separately Lean-checks the exact statements of its protected claim
families with `scripts/check-claims.sh`. A secondary pattern net independently
rejects `sorryAx`, `ofReduceBool`, `ofReduceNat`, and any `_native.` axiom, on
the grounds that the last of these adds the Lean compiler to the trusted code
base.

Blanc's live audit membership, total, and axiom-set distribution belong to
[Blanc's README trust section](https://github.com/skbaek/blanc/blob/main/README.md#verification-status)
and [Blanc's gate catalogue](https://github.com/skbaek/blanc/blob/main/scripts/GATES.md),
not to a duplicated count here. Most rows use the standard three axioms;
the rest pin smaller sets, down to none.

```
cd ~/jaune && python3 scripts/check-assurance-manifest.py   # rows and manifest agree
# the rows themselves are checked by the ordinary build (library `Assurance`)
cd ~/blanc && scripts/check.sh --no-build
```

`Blanc.wethCode_compile` is proved by `decide +kernel` — kernel evaluation of
the same reduction, with no raised elaboration limit and nothing added to the
trusted base. In particular it is not `native_decide`.

## What is deliberately absent, and what enforces the absence

An exhaustive scan of `Jaune/` and `Main.lean` finds **zero** occurrences of
each of the following:

| | |
|---|---|
| `@[extern]` | no compiled implementation replaces a Lean definition |
| `axiom` | no bespoke axiom |
| `opaque` | no declaration without a definition |
| `sorry` | no incomplete proof |
| `partial def` | no unverified recursion |
| `implemented_by` | no substituted implementation |
| `native_decide` | no compiler-evaluated decision procedure |
| `dbg_trace` | no tracing on a code path |

```
rg -n '^\s*@\[extern|^\s*axiom\s|^\s*opaque\s+\S+\s*:|\bsorry\b|^\s*partial\s+def|\bimplemented_by\b|\bnative_decide\b|\bdbg_trace\b' Jaune Main.lean
```

Run the same scan unanchored — matching the bare words anywhere, comments
included — and it returns 317 hits, none of them a declaration of these kinds.
288 are audit rows in the check modules under `Jaune/Check/`: 235
`#expect_axioms` rows, which name the axioms a theorem is allowed, and 53
`#union_axioms_of_modules` rows, which bound the axioms of every constant of a
module. Thirteen are `extern` inside the English words "external" and
"externally", in comments (opcode comments for `EXTCODESIZE` and its
neighbours, and remarks about external labels, binaries and externally
observed bytes). Nine are uses of "opaque" in comments (mostly typed-envelope
bytes that stay undecoded), and seven are comments about axioms: one about
keeping axiom sets exact, and six in the check modules' own comments, saying
what their rows enforce. No declaration of any of these kinds exists.

```
grep -rEn 'extern|axiom|opaque|sorry|partial def|implemented_by|native_decide|dbg_trace' Jaune/ Main.lean
```

The stricter scan is worth running yourself; it is the one a skeptical reader
reaches for, and it is better that this document has already told you what it
returns.

**Two gates keep a subset of that true, and it is important to know which
subset.** The absences are all real today; they are not all mechanically
defended, and a reader is entitled to know where the guarantee is a gate and
where it is a fact.

[`scripts/check-hygiene.sh`](scripts/check-hygiene.sh) — forbids `dbg_trace`
and `sorry` under `Jaune/`, `Examples/` and `JauneConsensus/` and in their
root and runner files, fail-closed against the committed
allowlist [`scripts/hygiene-allow.txt`](scripts/hygiene-allow.txt). Matching
is line-number independent, so the gate survives edits above an occurrence
but forces re-review if the matched text changes. It needs no Lean
toolchain and **runs in CI on every push and pull request**.

[`scripts/check-integrity.sh`](scripts/check-integrity.sh) — four fail-closed
rules, computed over the **transitive local import closure of `Jaune.lean`**,
traversed from `import Jaune.*` lines rather than hardcoded, so the gate can
never be satisfied by moving code out of reach:

- **R1** — no `partial def`, `implemented_by`, or `dbg_trace` under `Jaune/` or
  `Examples/`, in their roots, in `Main.lean`, or in `MemoryProbe.lean`.
  Absence with **no allowlist at all**: there is deliberately no carve-out and
  no row to add.
- **R2** — no `panic`/`panic!` in the closure, except exact allowlist rows.
- **R3** — no raw bang operation (`get!`, `set!`, `xs[i]!`, …) in the closure,
  except exact allowlist rows.
- **R4** — no stringly-typed semantic error carrier or string-driven semantic
  branch. Its scope is the closure *plus* the runner boundary
  (`Jaune/ChainStore.lean`, `Jaune/FixtureException.lean`, `Main.lean`) and the
  bounded memory probe `MemoryProbe.lean`, and it
  refuses a `PENDING` row outright: a new stringly semantic carrier can no
  longer be deferred, only reviewed in or rejected.

The allowlist for R2/R3/R4 is a **budget that only shrinks**.

```
scripts/check-hygiene.sh
scripts/check-integrity.sh
```

Today: hygiene reports 1 occurrence, allowlisted (the `@[csimp]` row below);
integrity reports 51 occurrences allowlisted, 0 pending, pending budget 0.

**The trust surface is now enforced, not merely reported.** `check-hygiene.sh`
fails on any un-allowlisted `axiom`, `opaque`, `@[extern]`, `@[implemented_by]`,
`@[csimp]`, `partial def`, `unsafe` or `native_decide` under `Jaune/`,
`Examples/` and `JauneConsensus/`, in `Jaune.lean`, `Examples.lean`,
`JauneConsensus.lean`, `ConsensusMain.lean`, `ConsensusBLSBench.lean`,
`ConsensusKZGVectors.lean` and `MemoryProbe.lean`, and in
the external-consumer smoke source, alongside the original `dbg_trace` and
`sorry`. Every one of these counts is zero except one: the allowlist carries
exactly one row, the proved `@[csimp]` substitution `Frame.runFueled_eq_cached`
in `Jaune/Implementation/CachedDriver.lean`. It is a kernel-checked equality
`Frame.runFueled = Frame.runFueledCached`, and it makes the compiled binary run the
implementation that shares calldata slices and caches instruction starts within
each frame. The tracer uses the same step with a proof that its result equals
`Jaune.step`. Both use `JumpTable.get_eq` to justify jump lookups against
`jumpable`. The row's written justification is in the allowlist. So the claim this document makes about Jaune's trusted path is
defended by a gate on every push rather than being a property of the source at
the moment someone last looked. Adding an allowlist entry is the only way to
introduce another, and that is a reviewable act with a written justification.

Three residual limits, stated so the gate is not read as more than it is.
`Main.lean` is outside its scope and is clean today as a matter of fact only.
It is a syntactic scan of this repository's own text, so it cannot see a
construct reached through a dependency — that is what the axiom audit is for. And it is not comment-aware,
so prose can trip it; the fix is to reword the prose, not to allowlist it.

**Why the syntactic scan is not redundant with the axiom audit.** `#print
axioms` is non-discriminating on exactly this surface: a declaration whose body
is supplied by `@[extern]` behind an `opaque` reports as depending on no axioms,
because the kernel never sees a body to collect from. (On current Lean it can
also under-report axioms reached through an imported inductive, lean4#15226,
which is why Jaune's audit uses its own walker.) A clean axiom audit is
therefore compatible with an arbitrarily large hole, and neither check implies
the other. The claim worth making is the conjunction — the audited axiom sets
are exactly as pinned, *and* nothing in the tree steps outside the kernel to
get there — and it is the conjunction that this repository gates.

Blanc has a separate `scripts/check-trust-surface.sh` for these forms in
`Blanc.lean`'s transitive import closure, and its axiom audit catches
dependency-closure changes for the named audited results. Neither Blanc gate
expands the scope of Jaune's gates.

**CI coverage.** The push/pull-request workflow
([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) runs four jobs: the
portable-environment unit tests; a static job running `check-hygiene.sh`,
`check-integrity.sh`, `check-consumer-boundary.py` and
`check-assurance-manifest.py`; `lake build`, which includes the axiom rows,
followed by `check-t8n.sh` and `check-u256.sh`; and the exact-revision Git
consumer smoke test. The nightly workflow runs the `--full` and `--bls`
conformance tiers.

## The known exceptions

**No `bv_decide` in the library.** `Jaune/Basic.lean`'s codec equation lemma
`Bytes.toU256_pair` closed with `bv_decide` until the Lean 4.34 migration
(`10ed5a4`, 2026-09-20) rewrote its proof to plain `simp`; no declaration
anywhere in the library uses `bv_decide` now, so there is nothing here for an
axiom reading to qualify. `Bytes.toU256_pair` was never covered by Jaune's
from-scratch audit either way — it sits outside the canonical execution
surface `scripts/ExecutionAxioms.lean` pins. `bv_decide` remains banned by
project policy inside the protected-theorem cone regardless, because some
configurations can produce a per-declaration `_native.bv_decide.ax_*` axiom
that a naive `#print axioms` or `Lean.collectAxioms` reading can miss when it
is reached through an imported inductive (lean4#15226) — which is exactly why
Jaune's own axiom evidence is never `#print axioms`, `collectAxioms`, or
`lean_verify`, but the from-scratch walk `Jaune.AxiomAudit.walk` runs for
every `#expect_axioms` pin, enforced by the default build (see [Destination
axiom audit](scripts/GATES.md#destination-axiom-audit)). Blanc, which does use
`bv_decide`, guards it
with a dedicated check (`scripts/check.sh`) that rejects `_native.` axioms by
name.

**51 retained allowlist rows, zero pending.** 43 R3 rows for explicitly
justified optimized or reference operations and 8 R4 rows for legacy renderers
and external parser boundaries — and **no R2 rows at all**, so there is no
`panic` anywhere in the closure. Every retained row is a reviewed `KEEP` naming
its wrapper, theorem, adapter, or boundary; no `PENDING` row remains and the
budget is 0. A retained row is a **scoped, mechanically checked exception**, not
an unclassified defect — but it is an exception, and 51 of them is the honest
count of places where the strong reading of "no raw bang operations, no
stringly-typed errors" does not literally hold.

**Thirty-nine `Jaune/` modules are outside the gate's closure.** None is in
`Jaune.lean`'s transitive import closure, so R2 and R3 do not inventory them:
the runner-side adapters (`Jaune/ChainStore.lean`, `Jaune/FixtureException.lean`,
`Jaune/FixtureTransition.lean`, `Jaune/T8n.lean`, `Jaune/MessageCall/Trace.lean`,
`Jaune/MessageCall/TraceJson.lean`, `Jaune/MessageCall/TraceEvent.lean`,
`Jaune/Run/BodyFactsT8n.lean`, `Jaune/Adapter/IO.lean`) and the executable
checks (`Jaune/BLSGuards.lean` and the twenty-nine `Jaune/Check/*.lean`
modules, library `JauneChecks`). `scripts/layering.json` classifies each. This is deliberate — none is
consensus surface, and no module of the closure imports one — and R1 and the
hygiene gate reach all of them, R4 reaches `Jaune/ChainStore.lean` and
`Jaune/FixtureException.lean`, but a reader auditing "which code do these rules
cover" deserves the boundary stated rather than inferred from a comment in a
shell script.

**`Main.lean` is tested, not proved, apart from one equivalence.** The fixture harness is about 2,000 lines of `IO`
that parse JSON, select cases, and compare roots. The exception is
`evaluateFixtureBlockObserved_accepts_iff_of_onChain` (`Main.lean:927`), the
block-acceptance equivalence between the fixture evaluator and
`BlockChain.runBlock`. JSON parsing, `decodeFixtureBlockBody`, store and loop
orchestration, and `IO` remain tested rather than proved, so every conformance
claim this project makes still passes through code that no theorem covers. R1
and R4 reach it. That distinction is the point of the next section.

## Testing versus proof

Everything in this section is evidence of a different kind from everything
above it. None of it is a theorem.

**Historical proof-of-work boundary.** When `rules.proofOfWork` is present,
Jaune checks the modeled header rules, including parentage, number and
timestamp, gas bounds, fork-dependent field shape and calculated difficulty.
It checks ommer limits, ancestry and headers and applies the modeled rewards.
It does not validate Ethash seals for either blocks or ommers: `mixHash`
(`prevRandao` in the header carrier) and `nonce` are not checked against an
Ethash result. Relative to the same modeled checks with a seal predicate,
this omission admits a superset of histories. A universal safety property
over that superset also holds on its valid-seal subset. An accepted witness
history does not establish proof-of-work minability; this boundary is not a
claim of complete equivalence to the pinned execution specification.

**Synthetic Constantinople boundary.** `Fork.constantinople` denotes
fixture-grounded EIP-1283 semantics, not an activated mainnet fork. It has no
mainnet activation and no pinned EELS differential oracle. At the pinned
target, the module named `constantinople` implements Petersburg's plain
SSTORE and is selected by `ConstantinopleFix`; the target refuses the
synthetic `Constantinople` label. General rule lookup controls which forks
this build can execute. A declared rule record or a fixture result does not
turn this synthetic boundary into a mainnet or EELS-conformance claim.

**The fixture corpora.** Jaune passes 100% of the blockchain-test fixtures
of the `execution-specs` release `tests@v21.0.3` whose fork lies in
[Byzantium, BPO2]: 73,716/73,716 cases and 8,282/8,282 files, the union of
the strict historical lane (`hist-full`) and the strict current-mainnet lane
(`full`), with no expected-failure allowance. The corpora are pinned by
commit and SHA-256 in
[`scripts/sources.json`](scripts/sources.json), with the bootstrap and
verification procedure in
[`scripts/vectors/SOURCES.md`](scripts/vectors/SOURCES.md), and
`scripts/env_doctor.py` verifies a checkout's identity against the pin rather
than trusting a path. That is good provenance. What the corpora establish is
agreement with the reference implementation **on the cases its authors thought
to write**. They establish nothing about unreached paths.

**The reference pins have distinct scopes.** The frozen Python oracle
`execution_specs.commit`, `4198b9c5996713b268aed602739d5aa40e277694`, ends at
Prague and remains the input to its registered vector generators. It is not
an identity claim for Jaune's whole current semantics. Osaka and BPO support
was originally built from EIP text and validated against `tests@v20.0.1`;
all three release fixture lanes (historical, current-mainnet and Amsterdam) now use `tests@v21.0.3` (`391d8a05d5cb182542ac7e7330c858b6ee03f990`),
and the transition-tool anchor is that same commit, on `forks/bogota`, which carries the two upstream `t8n`
output fixes (ethereum/execution-specs#3849 and #3361). Creation collides only
with nonzero nonce or nonempty code on every runnable fork. Storage-only
accounts may be created into; their storage is cleared before initcode, and
deleting an empty account clears its storage too. The release omitted the
upstream storage-only creation/deletion tests. Ten authored t8n cases cover
Prague, Osaka, BPO1, BPO2 and Amsterdam; they are substitute finite evidence,
not published release coverage or an upstream consensus claim. Five further
cases compare zero-value transaction, CALL and STATICCALL entry against the
pinned implementation; these entries preserve storage-only empty accounts.

The frozen Prague legacy corpus has five baselined FAILs, none a Jaune
defect: two Cancun-only files select no case under the tier's Prague filter
and fail closed rather than pass vacuously (Cancun passes in full in the
historical lane), and three multiply-invalid fixtures list expected
exceptions in their filler's check order while the frozen reference reports
exactly Jaune's (see [README.md](README.md#verification-status)). It also
retains five stale storage-collision files. They expect EIP-7610's
storage-only CREATE collision; EIP-7610 was never activated on any fork, and
the pinned EELS and production clients collide only on nonce or code. All ten cases in those files agree with the new pinned EELS on original-input
replay, including gas usage and poststate, but disagree with their old header
expectations. The owner accepted exactly those five classification changes;
the raw legacy regression gate remains RED and all fixture/baseline bytes are
unchanged. The independently pinned historical PR18 restoration is unmerged
and contains no Prague cases. The original official Amsterdam corpus still
has two BAL-header exception-name failures after the slot-number identity
repair. The separately approved `bal-header-format-v1` overlay changes those
two raw expected names, preserves execution inputs and outcomes, and makes the
strict 3,254-file Amsterdam full gate pass. Original failing results and the
official archive remain unchanged; this local correction is not an official
upstream release. Agreement on generated vectors or fixtures does not
establish equivalence to every part of any Python revision, nor final
Amsterdam support.

**The differential oracles** — 21,593 U256/word/hash cases
(`scripts/check-u256.sh`), 240 fake-exponential cases
(`scripts/check-fake-exp.sh`), the EC oracle (`scripts/check-ec.sh`), and 1,990
generated vector cases with 5 controls (`scripts/check-vectors.sh`, which since
2026-08-28 includes boundary-length sweeps at precompile addresses `0x02` and
`0x03`) — compare
Jaune against a **frozen Python implementation**. It shares no code with the
Lean, which is what makes the comparison meaningful, but it does share the
possibility of a common misreading of a specification. Two independent
implementations of the same misunderstanding agree perfectly.

[`scripts/GATES.md`](scripts/GATES.md) is the authoritative catalogue of every
gate, its exact command, pass criteria, and runtime. The next section,
Primitive provenance, tabulates this boundary primitive by primitive: what is
proved about each one's values, and what rests on finite testing alone.

## Primitive provenance

Each row below names one cryptographic primitive and the standard it answers
to. *Proved* names a theorem about the primitive's values, with the exact Lean
name; *Tested only* names finite evidence — the gate or script that runs it and
the corpus it runs over. The last eight rows are the consensus layer's
(`JauneConsensus/`); the rest serve the execution layer.

| Primitive | Reference (standard, section) | Transcription source | Proved (theorem names) | Tested only (corpora) |
|---|---|---|---|---|
| `Keccak-256` (KECCAK256 opcode, not a precompile) | NIST FIPS 202 §3 (`Keccak-p[1600,24]`), §4 (sponge), §5.1-5.2 (`pad10*1`, `KECCAK[c]`), Appendix B.1; Ethereum's KEC is `KECCAK[512](M, 256)` without SHA-3 domain bits | Port of the SHA3IUF C implementation (`Jaune/Hash.lean:281-282`); independent transcription `Jaune/KeccakSpec.lean` | `Bytes.keccak_eq_fips`, `ByteArray.keccak_eq_fips` and `ByteArray.keccak_eq_fips_of_le` (`Jaune/KeccakSpec.lean`), via `Keccak.FIPS.permutation_eq_keccakP` and the older `KECCAK.permutation_eq_referencePermutation` (kernel equals its in-file port); opcode-side `PlainOp.stepCore_keccak256_eq_reference` (`Jaune/MessageCall/KeccakFacts.lean:41`) relates the opcode to `Bytes.keccak` | `Jaune/Check/KeccakSpec.lean` empty-string guard; `check-u256.sh` keccak/keccak_ba vectors vs pinned EELS (83 cases; they test the hash value, which the theorems now state); fixture suites |
| `SHA-256` (0x02) | NIST FIPS 180-4 §4.1.2, §4.2.2, §5.1.1, §5.2.1, §5.3.3, §6.2.2 | Port of Mosnier's C (`Jaune/Hash.lean:158-159`); independent transcription `Jaune/SHA256Spec.lean:14-16` | `Bytes.sha256_eq_fips` (`Jaune/SHA256Spec.lean:740`) | `scripts/vectors/sha256.json` (81 cases); `check-vectors.sh`; fixtures |
| `RIPEMD-160` (0x03) | Dobbertin-Bosselaers-Preneel, FSE 1996 (Appendix A pseudo-code); ISO/IEC 10118-3:2004 (Dedicated Hash-Function 1); Yellow Paper Appendix E | Port of tiny-ripemd160 C (`Jaune/Hash.lean:11-12`); reference transcription `Jaune/RIPEMD160Spec.lean` | none (agreement shown by `#guard`s only) | `Jaune/Check/RIPEMD160Spec.lean` guards (8 published test values; kernel agreement on those plus 13 seam lengths); `scripts/vectors/ripemd160.json` (85 cases); fixtures |
| `BLAKE2 F` (0x09) | RFC 7693 §3.2 (F), §3.1 (G), §2.6-2.7; EIP-152 (framing) | `Blake2.compress` (`Jaune/Precompiles.lean:455`), source previously unstated; reference transcription `Jaune/Blake2Spec.lean` | none about values (`Blake2.roundWorkingVector_toArray`, `Blake2.roundsWorkingVector_toArray` relate the optimized rounds to the in-file readable rounds, not to the standard) | `Jaune/Check/Blake2Spec.lean` guards (EIP-152 vectors 4-7, four framing-failure classes, `BLAKE2b-512("abc")`, production agreement); `scripts/vectors/blake2F.json` (5 cases); fixtures |
| `MODEXP` (0x05) | EIP-198 (semantics); EIP-2565 and EIP-7883 (gas); EIP-7823 (length bound) | `Precompile.modexp` (`Jaune/PrecompileInput.lean:102`) via `Nat.powMod` (`Jaune/PrecompileInput.lean:122`) | none about values | `modexp_eip2565.json` (47 cases); `modexp_eip7883.json` (45 cases); 29 gas, complexity and length-bound `#guard`s, none on values (`Jaune/Check/Precompiles.lean:21-64`); fixtures |
| `secp256k1 recovery (ecrecover)` (0x01) | SEC 1 v2.0 §4.1.6; SEC 2 v2.0 §2.4.1; Yellow Paper Appendices E/F | `Precompile.ecrecover` (`Jaune/PrecompileInput.lean:41`) into `secp256k1.recover` (`Jaune/EC.lean:850`); ported from execution-specs (`Jaune/EC.lean:1-3`) | none about values | `check-ec.sh`: oracle constants generated offline (pinned coincurve/libsecp256k1, py_ecc, EELS) and embedded in `scripts/check-ec.lean` — one real signature for `recover`, plus curve-multiple cases; no ecrecover vector corpus; fixtures |
| `BN254 G1 add` (0x06) | EIP-196; EIP-1108 (gas) | `Precompile.ecAdd` (`Jaune/PrecompileInput.lean:126`) | none about values | `bn256Add.json` (16 cases); `check-ec.lean` multiples; fork gas guards (`Jaune/Check/Fork.lean:511-518`); fixtures |
| `BN254 G1 mul` (0x07) | EIP-196; EIP-1108 (gas) | `Precompile.ecMul` (`Jaune/PrecompileInput.lean:145`) | none about values | `bn256ScalarMul.json` (19 cases); `check-ec.lean` multiples; fork gas guards; fixtures |
| `BN254 pairing check` (0x08) | EIP-197; EIP-1108 (gas) | `Precompile.ecPairingCheck` (`Jaune/PrecompileInput.lean:282`) via `pairing` (`Jaune/EC.lean:753`) | none about values | `bn256Pairing.json` (14 cases); `twist` guards (`Jaune/Check/EC.lean:17-19`); fork gas guards; fixtures |
| `P-256 verify` (0x100) | EIP-7951 (supersedes RIP-7212); NIST FIPS 186-5 §6.4.2; SP 800-186 §3.2.1 (P-256) | `Precompile.p256verify` (`Jaune/PrecompileInput.lean:65`) into `secp256r1.verify` (`Jaune/EC.lean:928`) | none about values | `p256Verify.json` (782 cases: 567 accept, 215 reject); on-curve and order guards (`Jaune/Check/EC.lean:25-30`); fixtures |
| `BLS12-381 G1 add` (0x0B) | EIP-2537 (G1ADD) | `Precompile.bls12G1Add` (`Jaune/PrecompileInput.lean:198`); ported from py_ecc and EELS (`Jaune/BLS.lean:1-6`) | none about values | `add_G1_bls.json`, `blsG1Add.json` and their `fail-` files via `check-vectors.sh`; `check-legacy.sh --bls` (the EEST BLS/point-evaluation tier); fixtures |
| `BLS12-381 G1 MSM` (0x0C) | EIP-2537 (G1MSM) | `Precompile.bls12G1Msm` (`Jaune/PrecompileInput.lean:208`) via `bls12G1MsmSum` (`Jaune/BLS.lean:59`) | none about values | `mul_G1_bls.json`, `msm_G1_bls.head.json`, `blsG1Mul.json`, `blsG1MultiExp.head.json` and their `fail-` files via `check-vectors.sh`; `check-legacy.sh --bls` (the EEST BLS/point-evaluation tier); fixtures |
| `BLS12-381 G2 add` (0x0D) | EIP-2537 (G2ADD) | `Precompile.bls12G2Add` (`Jaune/PrecompileInput.lean:223`) | none about values | `add_G2_bls.json`, `blsG2Add.json` and their `fail-` files via `check-vectors.sh`; `check-legacy.sh --bls` (the EEST BLS/point-evaluation tier); fixtures |
| `BLS12-381 G2 MSM` (0x0E) | EIP-2537 (G2MSM) | `Precompile.bls12G2Msm` (`Jaune/PrecompileInput.lean:233`) | none about values | `mul_G2_bls.json`, `msm_G2_bls.head.json`, `blsG2Mul.json`, `blsG2MultiExp.head.json` and their `fail-` files via `check-vectors.sh`; `check-legacy.sh --bls` (the EEST BLS/point-evaluation tier); fixtures |
| `BLS12-381 pairing check` (0x0F) | EIP-2537 (PAIRING_CHECK) | `Precompile.bls12PairingCheck` (`Jaune/PrecompileInput.lean:268`) via `blsPairing` (`Jaune/BLS.lean:365`) | none about values (bilinearity shown by guards only) | `pairing_check_bls.json`, `blsPairing.shard1-8.json` (the 106 cases of `blsPairing.json`) and their `fail-` files via `check-vectors.sh`; bilinearity guard (`Jaune/BLSGuards.lean:44`); `check-legacy.sh --bls` (the EEST BLS/point-evaluation tier); fixtures |
| `BLS12-381 map Fp to G1` (0x10) | EIP-2537 (MAP_FP_TO_G1); RFC 9380 §6.6.3 (simplified SWU via an 11-isogeny, Appendix E.2) and §7 | `Precompile.bls12MapFpToG1` (`Jaune/PrecompileInput.lean:248`) via `blsMapFpToG1` (`Jaune/BLS.lean:455`) | none about values | `map_fp_to_G1_bls.json`, `blsMapG1.json` and their `fail-` files via `check-vectors.sh`; `check-legacy.sh --bls` (the EEST BLS/point-evaluation tier); fixtures |
| `BLS12-381 map Fp2 to G2` (0x11) | EIP-2537 (MAP_FP2_TO_G2); RFC 9380 §6.6.3 (simplified SWU via a 3-isogeny, Appendix E.3) and §7 | `Precompile.bls12MapFp2ToG2` (`Jaune/PrecompileInput.lean:258`) via `blsMapFp2ToG2` (`Jaune/BLS.lean:517`) | none about values | `map_fp2_to_G2_bls.json`, `blsMapG2.json` and their `fail-` files via `check-vectors.sh`; `check-legacy.sh --bls` (the EEST BLS/point-evaluation tier); fixtures |
| `KZG point evaluation` (0x0A) | EIP-4844 (point evaluation precompile); Deneb `polynomial-commitments.md` (`verify_kzg_proof`) | `Precompile.pointEvaluation` (`Jaune/PrecompileInput.lean:179`) via `verifyKzgProofImpl` (`Jaune/BLS.lean:548`) | none about values | `pointEvaluation.json` (1 case) via `check-vectors.sh`; `check-legacy.sh --bls` (the EEST BLS/point-evaluation tier); fixtures |
| SSZ serialize, deserialize, `hash_tree_root` (consensus layer) | `ethereum/consensus-specs` v1.6.1 `ssz/simple-serialize.md` (from v1.7.0 the SSZ specification lives in `ethereum/ssz-specs`; the pinned `v1.7.0-beta.4` carries no `ssz/` directory and its README points there) | the spec markdown and pyspec | `hashPair_eq` (`JauneConsensus/SSZ/Merkle.lean`, `JauneConsensus/Crypto/Sha256Pair.lean`) | `ssz_generic`, `ssz_static`, `merkle_proof`, `light_client` vectors |
| `hashPair` 256-bit fast path (consensus layer) | same SSZ merkleization | Jaune `Bytes.sha256` | `hashPair_eq`, `hashPair_eq_hashPairKernel` | `--bench-hash-pair` differential plus the corpora above |
| RFC 9380 hash-to-curve (`expand_message_xmd`, `hash_to_field`, SWU with isogeny, `map_to_curve` on G2) (consensus layer) | RFC 9380 §5.3 and §8 | the RFC text | none; `#guard` vectors only | RFC appendix vectors as guards (`JauneConsensus/Crypto/HashToCurveVectors.lean`), official `bls` vectors |
| BLS POP ciphersuite `BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_` (KeyValidate, CoreVerify, Aggregate, FastAggregateVerify, the `eth_*` wrappers) (consensus layer) | draft-irtf-cfrg-bls-signature-04 §§2.4 to 2.7 and §3.3; `specs/altair/bls.md` | the draft and the spec text | none; `#guard` vectors only | official `bls` vectors, including the infinity-pubkey case |
| BLS12-381 fast paths (fast Miller loop, fast final exponentiation, psi subgroup test, psi cofactor clearing) (consensus layer) | `specs/deneb/polynomial-commitments.md` as used; RFC 9380 App. G for the clearing steps | Jaune `BLS.lean` and the consensus crypto modules | none; differential guards only | in-tree guard files (`JauneConsensus/Crypto/G2SubgroupVectors.lean`, KZG vector files), official `bls` and `kzg` vectors |
| KZG for EIP-4844 (consensus layer) | `specs/deneb/polynomial-commitments.md` | the spec markdown | none | official `kzg` vectors, Deneb handlers; cross-checked against Jaune `verifyKzgProofImpl` |
| EIP-7594 cells (`compute_cells`, proofs, recovery, batch verification) (consensus layer) | `specs/fulu/polynomial-commitments-sampling.md` | the spec markdown | none (`fk20Points` reference vs `fk20PointsFft` fast path, differential) | official `kzg` vectors, Fulu handlers |
| shuffling (`compute_shuffled_index`) (consensus layer) | `specs/phase0/beacon-chain.md` | pyspec | none | `shuffling` vectors on both presets |
## The consensus layer

`JauneConsensus/` is an executable model of the Ethereum consensus layer for
Electra and Fulu, with Gloas in progress (goal `eip8282-gloas-cross-layer-v1`;
the Gloas runners not yet implemented refuse by name). It is transcribed from
`ethereum/consensus-specs` release `v1.7.0-beta.4` (tag commit
`aa16bb4c156184e9548a997d53efaf2a228a6304`, licence CC0-1.0). History: it was
first transcribed from `v1.6.1` (tag commit
`5fa6edcca8ab4cf548653e6680b17b9d3e04d225`) and moved to `v1.7.0-beta.4` on
2026-11-10 (Jaune `a09c3df9`). It is a separate library target. Blanc does not build it, and the
execution layer does not import it.

The claim is about tests, not proofs. The model passes the release's official
test vectors for those forks. That is evidence that the Lean matches the
Python specification on those cases. It is not a proof that they agree.

**Trusted base.** Pure Lean. There is no `@[extern]`, `opaque`, `partial`,
`unsafe`, `native_decide`, `panic` or `sorry` in `JauneConsensus/`. There is
no foreign code and no FFI. The hygiene gate scans `JauneConsensus/`, its
root and its runner with no new allowlist rows. Integrity rules R1 to R3
cover the consensus closure and `ConsensusMain.lean`; R4 covers the
consensus spec layer outside `Crypto/`, `UInt.lean` and `Harness/`. R5 bars defaulted reads
and raw `UInt64` in the spec layer outside `UInt.lean`, `Harness/` and
`Crypto/`. R6 bars nested actions in term-level `if` branches, because Lean
lifts such an action above the branch and an Electra-only read would then run
at Deneb. Axiom evidence is the union walk over `ConsensusAssurance`
(`scripts/ConsensusUnionAxioms.lean`), never `#print axioms`. The axioms are
the three standard ones.

**Vector provenance.** `scripts/consensus-vectors.json` pins `v1.7.0-beta.4`'s
`minimal`, `mainnet` and `comptests` tarballs, and, as a second, general-only
entry `general`, the `v1.6.1` `general` tarball (beta.4's own `general` tarball
holds only the 20 altair `bls` cases, with no `ssz_generic` or `kzg`), each by
name, size and SHA-256. History: until 2026-11-10 it pinned the three `v1.6.1`
tarballs (`general`, `minimal`, `mainnet`) and the inventory was
`scripts/consensus/inventory-v1.6.1.json`.
`scripts/consensus-vector-inventory.py` streams the tarballs, checks their
digests, and writes `scripts/consensus/inventory-v1.7.0-beta.4.json`. That file
records every case count by preset, fork, runner, handler and suite, plus
per-suite name and path digests, the `bls_setting` histogram, and the
per-case `config.yaml` set.
`scripts/consensus-verify-tree.py` compares an extracted tree file by file
with the digest-checked tarballs: same size, same SHA-256, nothing extra.
Run it once per extraction. No vector is ever edited. Where a vector
disagrees with the specification text, the vector's tag is followed and the
disagreement is recorded.

**The KZG trusted setup.** The setup is
`presets/mainnet/trusted_setups/trusted_setup_4096.json`; the generator reads
it from a `v1.6.1` checkout, and the file in `v1.7.0-beta.4` is byte-identical
(same SHA-256). The minimal preset's copy is byte-identical. Its SHA-256 is
`f8e44a31ebf0a6d0734dcb301b0716e2c77f3ae18ed0cab0870fbcc2ca55616f`.
`scripts/consensus-trusted-setup-generate.py` writes
`Crypto/TrustedSetup.lean` from that file. It refuses any other digest and
checks the entry counts and encodings. `--check` fails unless the committed
file is what the generator writes. The file is never edited by hand. The
setup points are decoded without a subgroup check. The decoder still rejects
points that are not on the curve. The pinned digest is what vouches for
subgroup membership. No Lean check does. This is a trusted input, like the
setup itself.

**Presets and configuration.** `Preset.lean` and `Config.lean` are generated
by `scripts/consensus-preset-generate.py` from the pinned release's
(`v1.7.0-beta.4`) `presets/` and `configs/` files, for phase0 through Gloas.
The generator refuses a checkout that is not at the tag commit, and `--check`
fails on any drift. Variables that no phase0 to Gloas specification file
mentions are left out of `Config`. These are the feature-fork and later-fork
versions, epochs and timings. The generated header lists them.

**The harness boundary.** The harness is `JauneConsensus/Harness/` and
`ConsensusMain.lean` (`lake exe jaune-consensus`). It reads vectors. It
defines no consensus behaviour, and its outputs are evidence only through
the checks below. It has its own Snappy raw-block decoder
(`Harness/Snappy.lean`) and YAML-subset reader (`Harness/Yaml.lean`), both
pure Lean and fail-closed. Every in-scope `.ssz_snappy` file decodes. The
`ssz_generic/uints/valid` cases check the Snappy decoder independently.
Before running a selection, the runner checks it against the inventory: case
counts, the name and file-path digests, `bls_setting` and the `config.yaml`
set. It refuses an empty selection, a missing or extra case or file, and any
mismatch. Contents are vouched for by the tarball digests together with
`consensus-verify-tree.py`. Verdicts are strict all-PASS. A runner or
handler without an implementation fails. Nothing is skipped. There is no
expected-failure list. The `eip7805` feature fork is refused by name, and
so is Gloas for every runner outside `gloasRunners`
(`Harness/Discovery.lean`). `ConsensusFork.rules?` resolves Gloas to nothing, so
nothing falls back to Fulu; the admitted Gloas runners run the separate Gloas
modules. Fork-choice vectors verify signatures unless `JAUNE_CONSENSUS_FC_BLS=0`
(the catalogue records both modes). Caches live only in the harness, never
in the semantics.

**Accepted divergences.** Each was checked against the code on the candidate.
`compute_proposer_index` and both `get_next_sync_committee_indices` run for
`samplingFuel = 2 ^ 28` iterations (`Accessors.lean`, `EpochAccessors.lean`)
and reject on exhaustion, where pyspec loops unbounded. Under a random-oracle
reading of the hash the exhaustion probability is negligible, and the code
says so at each site. `get_ancestor`, `filter_block_tree`, `get_head` and
the descendant walks in `Sync.lean` bound each walk by the number of stored
blocks plus one (`ForkChoice.lean`). Exhaustion rejects. That needs a cycle
in the parent relation, which needs a hash collision. `process_slashings`
adds and multiplies with checked operations (`Epoch.lean`) and rejects past
`2^64 - 1`, where pyspec sums in unbounded integers and clamps with `min`.
Reaching it needs more slashed Gwei in one window than exists. Reviewers
also flagged the BLS-switch paths: `getNextSyncCommittee` and the
sync-aggregate subtract path thread `blsActive` explicitly and use
`STUB_PUBKEY` when off (`EpochAccessors.lean`, `Block.lean`). Cases that
need real BLS carry a `bls_setting` that keeps it on, so no vector reaches
the flagged inputs.

**What is only differential.** These fast paths have a kept reference and
agree with it on tested inputs. Nothing more is claimed. `fk20Points` (direct
MSMs) is the reference for `fk20PointsFft` (Toeplitz products in the frequency
domain) in `Crypto/KZGCells.lean`, beside `fftField` and `cosetFftField`.
`g2SubgroupCheckFast` is the psi-based G2 subgroup test in
`Crypto/G2Subgroup.lean`, pinned by differential guards. The fast Miller
loop and fast final exponentiation in `Jaune/BLS.lean` sit beside
`blsPairingReference` and a square-and-multiply reference; the Frobenius map
`x ↦ x^p` they use is checked by guards on Miller-loop values, not proved.
`clearCofactorG2` (the ten-step RFC G.3 clearing) sits beside
`clearCofactorG2Reference` (multiply by `MapFp2ToG2.hEff`) in `Crypto/HashToCurve.lean`.
KZG and the EIP-7594 cell functions are checked against the official `kzg`
vectors and against Jaune's own `verifyKzgProofImpl`. RFC 9380
hash-to-curve and the signature ciphersuite are checked against RFC
appendix vectors and the official `bls` vectors.

**The cross-layer fork pairing.** Electra pairs with Prague. Fulu pairs with
Osaka, BPO1 and BPO2. Gloas pairs with Amsterdam, declared and refused.
Deneb pairs with Cancun as Electra's pre-fork side. `decide` proves the
ties against Jaune's rule data: the blob ceilings, the request types, and
the pairing with its inverse (`Fork.lean`). `ExecutionRequestsList`, the
result type of `get_execution_requests_list`, is `List Bytes`
(`Fork.lean`). That is the type Jaune's execution layer hashes, so a statement
that joins the two layers needs no conversion.

**Consensus-primitive provenance.** The consensus layer's primitives — SSZ
merkleization and its `hashPair` fast path, RFC 9380 hash-to-curve, the BLS
POP ciphersuite, the BLS12-381 fast paths, KZG for EIP-4844, EIP-7594 cells,
and shuffling — have rows in [Primitive provenance](#primitive-provenance),
in the same table as the execution-layer primitives.

## What the theorems actually say — and what this document does not answer

This document is about whether the proofs are **sound**. It is not about
whether they are the **right theorems**.

Those are different questions and conflating them produces a document that
answers neither. A proof can be impeccable — standard axioms, no `sorry`, no
compiler in the trusted base — and still establish a property weaker or
narrower than a reader assumes from its name. Blanc's solvency results are
conditioned on hypotheses (notably that the WETH account's code is what
`Prog.compile weth` emits, which is exactly why `wethCode_compile` is audited
alongside them), and what "preserves solvency" quantifies over is a matter of
reading the statements.

Two open questions are tracked and deliberately not answered here: whether the
compiled contract is convincingly *the* WETH contract in every relevant aspect,
and whether the currently verified safety property is the strongest one worth
stating. Read the statements in
[`Blanc/Solvent.lean`](https://github.com/skbaek/blanc/blob/main/Blanc/Solvent.lean);
do not infer them from this document or from a theorem's name.

**`Jaune.Bytes.keccak_eq_fips` in `Jaune/KeccakSpec.lean`** states Keccak-256
against its standard. The theorem is

```lean
theorem Bytes.keccak_eq_fips (m : Bytes) : Bytes.keccak m = Keccak.FIPS.keccak256 m
```

with axioms `[propext, Classical.choice, Quot.sound]`, and
`ByteArray.keccak_eq_fips` (every `loc`/`sz`, the range zero-extended past the
end as `ByteArray.keccak` documents) carries it to the ranged kernel.
`Keccak.FIPS.keccak256` is a transcription of **NIST FIPS 202** itself — the
1600-bit state string and its array view of §3.1, the step mappings θ, ρ, π, χ
and ι of §3.2 in the standard's `(x, y, z)` indexing, with ρ's offsets computed
by Algorithm 2's `t`-loop and the round constants by Algorithm 5's LFSR,
Keccak-p[1600, 24] of §3.3, SPONGE and pad10*1 of §4 and §5.1, `KECCAK[512](M,
256)` of §5.2, and Appendix B.1's byte/bit conversions — written from the
published standard and citing it declaration by declaration. It shares no
declaration with the kernel's `KECCAK` namespace. The older
`Jaune.KECCAK.permutation_eq_referencePermutation` (`permutation ws = referencePermutation roundConstants ws UInt64.leftRotation`, axioms
`[propext, Quot.sound]`) still says only that the unrolled kernel equals the
retained port of Andrey Jivsov's C implementation above it in `Jaune/Hash.lean`;
it is now an intermediate, and `Keccak.FIPS.permutation_eq_keccakP` is the statement
that ties the permutation to Keccak-p[1600, 24]. The right-hand side ends with
one convention FIPS 202 does not fix: the 32-byte digest is read as a
big-endian 256-bit word, digest byte 0 most significant, through
`UInt64.ofBytes` in `Jaune/Basic.lean` (Ethereum's convention for hash words).
As for SHA-256 below, the theorem does not excuse a reader from checking the
right-hand side against the standard. `scripts/check-u256.sh`'s 83 keccak
vectors test the hash value itself, which the theorems now state; they are
kept unchanged for now. The opcode's call site is covered separately, by
`PlainOp.stepCore_keccak256_eq_reference` and the fixture corpora.

**`Jaune.Bytes.sha256_eq_fips` in `Jaune/SHA256Spec.lean` is a stronger claim
than `permutation_eq_referencePermutation`, and the whole of the difference is the reference.** The
theorem is

```lean
theorem Bytes.sha256_eq_fips (m : Bytes) : Bytes.sha256 m = SHA256.FIPS.hash m
```

with axioms `[propext, Classical.choice, Quot.sound]`. `SHA256.FIPS.hash` is a
transcription of **NIST FIPS 180-4** itself — the six logical functions of
§4.1.2, the constant tables of §4.2.2 and §5.3.3, the padding condition of
§5.1.1, the block parsing of §5.2.1, and the sixty-four-entry message schedule
and round assignment of §6.2.2 — written from the published standard and citing
it declaration by declaration, rather than being a port of someone's C. It
shares no declaration with the kernel's `SHA256` namespace, and its constant
tables are independent transcriptions rather than reads of `roundConstants` and
`initChunk` — which is what `SHA256.roundConstants_eq` and
`SHA256.initChunk_eq`, both `rfl`, record.

So for SHA-256, as for Keccak-256 above — the only two primitives with such a
theorem (see [Primitive provenance](#primitive-provenance)) — the theorem says
the optimized kernel computes the published function on every input, and a reader who knows SHA-256 can check its right-hand side against the
document rather than against other Jaune code. What the theorem cannot do is
excuse that reader from reading — whether the transcription is faithful to the
standard is a human judgement, which is why it cites its sections and is kept
readable rather than convenient. The differential vectors at precompile
addresses `0x02` and `0x03` are untouched by the theorem and are kept: they
check a different thing, the precompile's gas and output framing around the
hash.

## Regenerating everything above

```
cd ~/jaune
cat lean-toolchain
python3 -c "import json;print([(p['name'],p['rev'],p.get('inputRev')) for p in json.load(open('lake-manifest.json'))['packages']])"
rg -n '^\s*@\[extern|^\s*axiom\s|^\s*opaque\s+\S+\s*:|\bsorry\b|^\s*partial\s+def|\bimplemented_by\b|\bnative_decide\b|\bdbg_trace\b' Jaune Main.lean
scripts/check-hygiene.sh
scripts/check-integrity.sh
python3 scripts/check-assurance-manifest.py
lake build        # elaborates the axiom rows; on a coordinated host use its build launcher

cd ~/blanc
scripts/check-trust-surface.sh
scripts/check.sh --no-build
scripts/check-claims.sh
```

If any figure in this document disagrees with those commands, the commands are
right.
