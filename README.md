# Jaune

[![CI](https://github.com/skbaek/jaune/actions/workflows/ci.yml/badge.svg)](https://github.com/skbaek/jaune/actions/workflows/ci.yml)

**[skbaek.github.io/jaune](https://skbaek.github.io/jaune/)** — the guided
tour: claim, evidence, trust boundaries, roadmap.
**[Blanc](https://github.com/skbaek/blanc)**
([site](https://skbaek.github.io/blanc/)) — the sibling project: a
verification stack built on these semantics, which proves theorems about
Ethereum bytecode as it is deployed and offers a native contract language with
a verified compiler. It is Jaune's end-to-end case study.

**Jaune** is an executable formal specification of the EVM in Lean 4. It
passes **100% of the blockchain-test fixtures** of the
[execution-specs](https://github.com/ethereum/execution-specs) release
`tests@v21.0.3` whose fork lies in **[Byzantium, BPO2]**: **73,716/73,716
cases in 8,282/8,282 files**, including every transition fixture whose two
endpoints are both in that range, with no expected-failure allowance. Two
strict all-PASS lanes produce it: the historical lane (Byzantium through
Cancun plus three transitions, 39,218 cases / 3,553 files) and the
current-mainnet lane (Prague through BPO2 plus three transitions, 34,498 cases
/ 4,729 files). The release's other fixture formats (`state_tests`, engine,
sync and transaction tests) serve other consumers; the runner refuses them,
so they are not part of this claim. Its semantics are demonstrated sufficient for real
verification: in Blanc's former contract corpus (archived at tag
[`corpus-v1-20261105`](https://github.com/skbaek/blanc/tree/corpus-v1-20261105),
outside Blanc's current library), a WETH implementation's solvency was proven
to be preserved over every state reachable along a valid configured chain,
including histories that cross scheduled fork activations, through a verified
compiler, with no `sorry` and no `native_decide` in the trusted path. Jaune is MIT-licensed.

Jaune was originally written from the Yellow Paper, then rebuilt on a pinned
2025 execution-specs revision; later forks were implemented and checked
explicitly. The frozen legacy fixture corpus is retained as independently-filled
regression evidence. It has five unchanged baseline failures, none a Jaune
defect: two Cancun-only files select no case under the ordinary tier's Prague
filter and fail closed rather than pass vacuously (Cancun itself passes in full
in the historical lane), and three multiply-invalid fixtures list expected
exceptions in their filler's check order, while the frozen reference reports
exactly Jaune's. Five further files expect a storage-only CREATE collision from
EIP-7610, which never activated on any fork; their original inputs replay in
agreement with the pinned reference. The raw legacy gate is therefore RED on
exactly those five accepted files, as described below.

## Prerequisite

You need to have [elan](https://github.com/leanprover/elan) installed.

## Installation

```sh
lake exe cache get Mathlib.Data.Nat.Basic Mathlib.Data.List.Lemmas \
  Mathlib.Data.List.TakeDrop Mathlib.Data.List.TakeWhile \
  Mathlib.Data.UInt Mathlib.Tactic.NormNum Mathlib.Data.List.Chain
lake build
```

Jaune depends on mathlib. `lake exe cache get` downloads prebuilt artifacts;
without it `lake build` compiles mathlib from source, which takes hours rather
than the minute the build itself needs.

Those seven modules are Jaune's entire mathlib import surface, the exact set
returned by `grep -rh '^import Mathlib' Jaune/ Jaune.lean Main.lean`; nothing
else in the default build imports mathlib. `cache get` takes them as module
names: at this mathlib pin the file-path form (`Mathlib/Data/Nat/Basic.lean`)
is refused as a non-existing path. Naming them fetches only the modules that
surface transitively depends on, instead of every artifact in mathlib, which is
what a bare `lake exe cache get` does. Measured from an empty mathlib cache on
2026-09-24: 872 files, about 70 MB downloaded, unpacking to about 590 MiB
under `.lake/packages/mathlib/.lake`, on top of about 680 MiB of dependency
Git clones. A bare `lake exe cache get` still works and is the right choice if
you intend to import more of mathlib yourself.

A package that requires Jaune usually resolves it with `lake update`. That
command runs mathlib's post-update hook, which runs a bare `lake exe cache get`
and so fetches the full mathlib cache. To fetch only the seven modules above,
run `lake update` with `MATHLIB_NO_CACHE_ON_UPDATE=1`, which the hook honours,
and then the command above.

## Proving execution properties

[`API.md`](API.md) is the guide for proof authors: supported imports and
declarations by task, and what compatibility this revision does and does not
promise. [`Examples/README.md`](Examples/README.md) walks through the checked
examples and installation through an exact Git dependency.

## Optional enhanced agent workflow

Jaune is standalone: the installation above is complete, and Creme is not a
build dependency. For the optional shared Jaune/Blanc agent workflow, clone the
public Creme repository alongside Jaune (and Blanc when needed), launch the
agent client with Creme as its project directory, and follow
`../creme/docs/guides/execution.md` for host setup and coordination. Jaune's
repository-specific commands and pass criteria remain in `scripts/GATES.md`.

## Usage

`lake exe jaune /path/to/fixture.json`

Runs one blockchain-test fixture file. The fixture corpora are not in this
repository; install the pinned current-mainnet release first, and run fixtures
from its `blockchain_tests` directory:

```sh
python3 scripts/bootstrap_mainnet.py     # ~/eest-mainnet-v21.0.3
FIX=~/eest-mainnet-v21.0.3/fixtures/blockchain_tests
lake exe jaune $FIX/for_prague/ported_static/vmArithmeticTest/mul/mul.json
```

EEST fills one test into sibling trees — `blockchain_tests`,
`blockchain_tests_engine`, `blockchain_tests_engine_x`, `state_tests` and
`transaction_tests` — under a single file name. Only `blockchain_tests` is this
runner's; the rest describe a different consumer, and a file from one of them is
refused by name rather than run.

Every option is a filter: each one only narrows the set of cases that run, and
the selection is always narrowed to the networks this build supports. The run
fails if no case survives, so a green run never means "nothing was checked".

Given no `--network`, every supported case in the file runs under the rules its
own `network` label names. A file holding a mix of networks contributes its
supported part; a file with no case in the supported fork range is reported
as out of scope rather than passing vacuously. The range now begins at
Byzantium; earlier forks remain out of scope.

| option | means |
|---|---|
| `--network <label>` | run only cases at this network; not repeatable |
| `--name <case>` | run only these cases; repeatable |
| `--notName <case>` | skip these cases; repeatable |
| `--index <n>` | run only the case at this index |

`lake exe jaune --help` prints the supported network labels. It derives them
from the build rather than from a written list, so they cannot drift.

The runner takes exactly one file. Fixture *trees* are enumerated by
`scripts/check-legacy.sh --dir`, which records a classification per file against a
baseline — see [`scripts/GATES.md`](scripts/GATES.md). The alternate modes
`--vectors <address> <file>`, `--u256 <file>`, and `--fake-exp <file>` run the
pinned differential oracles and are likewise driven by those gates.

## The `t8n` transition tool

`lake exe jaune t8n` reads a pre-state (`alloc`), an environment (`env`) and a
transaction list (`txs`), executes one state transition outside any
block-validation context, and emits `result` and the post-state `alloc`. This
is the interface every transition tool in the ecosystem exposes, and it is how
a test framework, a differential campaign or a third-party cross-check drives
an implementation without bespoke integration.

```sh
lake exe jaune t8n \
  --input.alloc alloc.json --input.env env.json --input.txs txs.json \
  --output.result result.json --output.alloc out-alloc.json \
  --state.fork Prague --state.chainid 1
```

Inputs may be read from a single stdin document instead, by naming `stdin` as
any `--input.*` value; outputs may be written to `stdout` the same way.
Options accept `--flag value` and `--flag=value` alike. `--state-test` applies
exactly one transaction with no system operations.

**The advertised lane is Byzantium, ConstantinopleFix (Petersburg), Istanbul,
MuirGlacier, Berlin, London, ArrowGlacier, GrayGlacier, Paris, Shanghai, Cancun,
Prague, Osaka, BPO1, BPO2 and Amsterdam.** Unsupported input fails closed.
Synthetic EIP-1283 `Constantinople` is fixture-only: Jaune can execute its
fixtures, but both `t8n` and the pinned target refuse that target label. There is no
default fork and no fallback: an out-of-lane `--state.fork`, a missing one, an
unrecognised flag, an unrecognised input field, and the RLP-string form of
`txs` are each an explicit error with a non-zero exit. `t8n` does not trace:
`--trace`, its variants and `--opcode.count` are refused rather than ignored;
tracing is the separate [`jaune-trace`](#tracing-an-execution).

`lake exe jaune t8n --info` is the handshake: the version, the Lean toolchain,
the fork lane, the modes, and the corpus and oracle pins, all read from
[`scripts/sources.json`](scripts/sources.json) rather than restated.
`lake exe jaune t8n --forks` prints the lane alone, on one line, from any
working directory; `lake exe jaune -v` prints the banner a framework
identifies the binary by.

Conformance is gated. `scripts/check-t8n.sh` compares 76 cases against
goldens generated from a pinned `execution-specs` revision, with every
normalization and declared difference explicit — see
[`scripts/t8n/README.md`](scripts/t8n/README.md) for the corpus, the
generator, and the registry of declared differences.

**Case study:** [What a full-output reader sees in
`t8n`](https://skbaek.github.io/jaune/t8n-case-study.html) records a pinned three-way
comparison with EELS and Geth: two transition-tool emission divergences, why
the ordinary fixture path did not expose them, their upstream filings, and the
exact boundaries: no consensus impact, and no known fixture-corpus impact.

## Tracing an execution

`lake build jaune-trace` builds a separate tracer, outside `Jaune.lean`'s
import closure. `.lake/build/bin/jaune-trace REQUEST.json OUTPUT_DIRECTORY`
runs one explicitly identified message or signed transaction and writes its
trace; `scripts/compare-traces.py` lines that trace up against another one,
step by step, under the fields you select. For Geth, convert its call-frame
trace with the [adapter](scripts/GETH_TRACE_ADAPTER.md) first. The comparison
shows where two executions part ways; it does not name the Lean definition
responsible. The request format, the message-versus-transaction boundary and
worked examples are in [`scripts/TRACE_PRODUCTION.md`](scripts/TRACE_PRODUCTION.md).

## External test fixtures

The fixture suites use pinned data outside this repository. See
[`scripts/vectors/SOURCES.md`](scripts/vectors/SOURCES.md) for the safe
execution-specs/legacy-fixture and EEST bootstrap, frozen Python oracle,
environment doctor, path overrides, disk requirements, and long-test
requirements.

## Consensus layer

Jaune contains an executable specification of the Ethereum consensus layer
for Electra and Fulu, written in pure Lean from `ethereum/consensus-specs`
release `v1.7.0-beta.4`. It passes every case of that release's official
test vectors whose fork is Electra or Fulu, on the minimal and mainnet
presets and in the fork-choice compliance (`comptests`) suites, plus the
phase0 shuffling cases and every general-preset case those forks use, with no
expected-failure allowance: 28,030/28,030 in-scope cases (5,509 general,
16,865 minimal, 2,712 mainnet, 2,944 comptests). The general-preset cases come
from release `v1.6.1`, because `v1.7.0-beta.4`'s general vectors hold only 20
`bls` cases. Gloas is in progress and is not claimed here. It does so under
Jaune's existing trusted base and gate discipline: pure Lean with no FFI, the
R1 to R6 integrity rules over the consensus modules, and axiom evidence by the
repository's union walk. The consensus lane's commands are in
[`scripts/GATES.md`](scripts/GATES.md).

Not claimed:

- That the Lean equals the Python specification. Vectors are evidence from
  testing, not proof, as for the execution layer.
- Anything about any client implementation.
- Any fork other than Electra and Fulu, except the Deneb state and blocks
  that Electra's `fork` and `transition` vectors need as their pre-fork side.
- Any cross-layer theorem, or any proved property of the consensus layer.
  Those are future work.
- Performance at real mainnet state scale, or anything about ZK.
- That Jaune is Ethereum.

## Verification status

- **What you are trusting** — [`TRUSTED.md`](TRUSTED.md) states the trusted
  base exactly: the kernel and pins, the axioms, what is deliberately absent
  and which gate enforces each absence, the known exceptions, and where the
  line between testing and proof falls. Every figure in it names the command
  that regenerates it.
- **SHA-256 and Keccak-256 compute their published functions, by theorem.**
  [`Jaune/SHA256Spec.lean`](Jaune/SHA256Spec.lean) and
  [`Jaune/KeccakSpec.lean`](Jaune/KeccakSpec.lean) transcribe NIST FIPS 180-4
  and FIPS 202 section by section, and `Jaune.Bytes.sha256_eq_fips` and
  `Jaune.Bytes.keccak_eq_fips` prove the optimized kernels equal to those
  transcriptions for every input, with the standard axioms and no `sorry`.
  Keccak-256 here is Ethereum's `KECCAK[512](M, 256)`, without SHA-3's
  domain-separation bits. The reader still owes the transcriptions a read,
  which is the point of citing the standard at every declaration.
  [`TRUSTED.md`](TRUSTED.md) states exactly what the theorems do and do not
  claim, and gives the provenance of every other primitive.
- **Runnable forks:** Byzantium through Cancun, followed by Prague, Osaka,
  BPO1, BPO2 and the Amsterdam snapshot, with configured fork transitions.
  Jaune passes 100% of the `tests@v21.0.3` blockchain-test fixtures in
  [Byzantium, BPO2] — 73,716/73,716 cases, 8,282/8,282 files — as the union
  of the two strict lanes below. Outside that range lie only pre-Byzantium
  forks, Amsterdam (its own lane) and transitions naming Amsterdam or later.
  The historical EEST lane passes all 39,218 cases (3,553 files) selected by
  its v21.0.3 manifest. Synthetic EIP-1283 Constantinople has legacy-fixture
  evidence but no independent EELS oracle or target golden. Muir Glacier,
  Arrow Glacier and Gray Glacier have no static EEST or legacy suite; their
  difficulty and transition-tool evidence is described in the gate catalogue.
  Jaune's primary Prague evidence is the strict all-PASS
  current-mainnet lane over the separately installed `execution-specs`
  `tests@v21.0.3` release: 2,342/2,342 Prague fixtures and 4,729/4,729 across
  the whole manifest, with no expected-failure allowance. Its generated
  manifests activate Prague as a whole suite
  (`scripts/check-mainnet.sh --suite prague`, or the deterministic
  `--suite smoke`).
- **Static Osaka is supported.** Its complete execution delta is implemented:
  EIP-7823 and EIP-7883 (`MODEXP` bounds/repricing), EIP-7939 (`CLZ`), EIP-7951
  (`P256VERIFY`), EIP-7825 (transaction gas cap), EIP-7594 (six blobs per
  transaction), EIP-7918 (blob reserve price), and EIP-7934 (original block-RLP
  size). `scripts/check-mainnet.sh --suite osaka` is a strict all-PASS gate;
  the pinned manifest is 2,349/2,349 files (17,463 cases).
- **BPO1 and BPO2 are supported as rule data** (EIP-7892): each is Osaka with a
  different blob target, ceiling, and base-fee update fraction, and nothing
  else. A chain selects them from its own activation schedule, so a fixture
  labelled `OsakaToBPO1AtTime15k` runs through the configured block-import API
  and each block's timestamp chooses its rules.
  `scripts/check-mainnet.sh --suite transitions` is a strict all-PASS gate over
  the 16 files (115 cases) whose transition labels name two supported forks.
  `--suite bpo1` and `--suite bpo2` run the release's static fixtures for each,
  11 files (190 cases) apiece, and both are part of `--suite full`.
- **`Amsterdam` runs against `tests@v21.0.3`.**
  `Fork.amsterdam.rules?` resolves to `amsterdamRules`, its complete rule
  record: the repriced gas numbers and EIP-8037's state-gas dimension (the
  metering goal), EIP-7954's code limits, EIP-7843 `SLOTNUM`, EIP-8024
  `DUPN`/`SWAPN`/`EXCHANGE` (with the jumpdest set proved unchanged),
  EIP-8282's two further request contracts, and EIP-7928's block-level access
  list — read set, builder, canonical encoding, item rule and header hash check
  — every number machine-checked against the pinned `execution-specs` revision
  by `scripts/check-fork-constants.sh`. The total transaction gas limit is
  `2^32 - 1`; the independent execution-gas bound remains `2^24`. In the authored
  five-fork corpus, storage-only creation follows the pinned reference: nonce or
  code causes a collision, storage alone does not, and creation wipes old storage
  before initcode. Empty-account deletion also clears storage.
  Amsterdam retains its own suite lane (`python3 scripts/bootstrap_mainnet.py
  --lane amsterdam`, `scripts/check-mainnet.sh --lane amsterdam --suite
  amsterdam`), inventoried in `scripts/amsterdam/manifests.json`. All four of
  its suites run: the static `Amsterdam` suite and its smoke tier, and the
  `BPO2ToAmsterdamAtTime15k` transition suite together with the union of both.
  The static suite contains 3,195 files (26,417 cases), and transitions add
  59 files (193 cases). At `tests@v21.0.2` the explicitly approved two-fixture
  correction `bal-header-format-v1` made all 26,542 cases (3,239 files) pass
  the strict full gate; it binds that release and is not registered at
  `tests@v21.0.3`, where the strict full gate is RED until it is re-derived:
  the official archive's full run reports 3,252 PASS and the same two
  BAL-header exception-name failures, whose raw expectations upstream has not
  changed. Earlier
  four-failure results remain historical; Jaune's header-width identity repair
  resolved the two slot-number findings. The overlay changes only two raw
  expected exception names plus generation metadata; it preserves block wire
  bytes, payloads, prestate and poststate. It is a local registered correction,
  not a newly published official release (see
  [`scripts/GATES.md`](scripts/GATES.md#the-amsterdam-lane)).
  The committed 76-case transition-tool corpus includes the 30 Amsterdam
  metering cases and compares against the pinned executable reference.
  `jaune t8n --forks` advertises the 16 target-backed forks listed above.
  Ten authored cases cover
  storage-only creation and deletion across five of them (Prague, Osaka, BPO1,
  BPO2, Amsterdam). The upstream release
  fixtures for those ten creation/deletion scenarios were skipped and are absent;
  no pre-Prague storage-only creation/deletion coverage, and no upstream
  consensus on those skipped scenarios, is claimed.
  Five further cases compare zero-value transaction, CALL and STATICCALL entry
  against pinned EELS, with storage-only empty accounts retaining their storage.
- **Frozen arithmetic/vector oracle:** [execution-specs](https://github.com/ethereum/execution-specs)
  `mainnet` at commit
  [`4198…7694`](https://github.com/ethereum/execution-specs/tree/4198b9c5996713b268aed602739d5aa40e277694)
  (committed 2025-07-24).
- **Pinned fixture corpora** — never committed here; provisioned by
  `scripts/bootstrap_*.py`, with provenance in
  [`scripts/sources.json`](scripts/sources.json) and
  [`scripts/vectors/SOURCES.md`](scripts/vectors/SOURCES.md):
  - *legacy* — `ethereum/tests` @ `3129f16` (plus its `LegacyTests` @ `2339b9a`);
  - *EEST* — release `v5.4.0` (SHA-256 `92cf1b47…`).
  - *current mainnet* — `execution-specs` `tests@v21.0.3` @ `391d8a0`, asset
    SHA-256 `46bd48fb…`; installed separately at `~/eest-mainnet-v21.0.3`.
- **Gate catalogue** — [`scripts/GATES.md`](scripts/GATES.md) is the
  authoritative reference for every verification gate: exact commands, pass
  criteria, runtimes, and which gate to reach for when. The legacy, current-
  mainnet, and vector harnesses take `--jobs auto`; it sizes parallelism from
  the job's effective memory and CPU limits, while a positive numeric count is
  an explicit override.
- **Conformance tiers** ([`scripts/check-legacy.sh`](scripts/check-legacy.sh)), each compared
  against a committed baseline. The gate passes iff **every** file's PASS/FAIL
  matches its baseline — a regression gate, not an all-green one:

  | tier | files | committed baseline |
  |---|---|---|
  | `--depth` | 67 | all PASS |
  | `--smoke` | 174 | 173 PASS, 1 FAIL (`InvalidBlocks/bcStateTests/EmptyTransaction.json`, multiply-invalid; see below) |
  | `--bls` | 29 | all PASS (hand-authored target) |
  | `--full` | 2983 | 2978 PASS, 5 FAIL (diagnosed; none a Jaune defect)¹ |

  ¹ The raw full run today reports 2,973 PASS / 10 FAIL: the five baselined
  FAILs plus five accepted stale EIP-7610 storage-collision files, explained
  below.

  These tracked baselines contain only portable `STATUS<TAB>path`
  expectations. Per-fixture wall times are machine-specific and live in
  gitignored `scripts/baseline-<tier>-times.txt` files, initialized by each
  checkout's first complete sequential run. CI keeps comparing the tracked
  statuses and does not require a shared performance baseline.

  The frozen `ethereum/tests` corpus is retained as an independently-filled
  regression instrument. Its `--full` tier is the entire `BlockchainTests`
  corpus, including the `GeneralStateTests/` subtree. Its five baselined FAILs
  are diagnosed, and none is a
  defect in Jaune: two
  (`stEIP1559/intrinsicCancun.json`, `bcEIP1559/intrinsicOrFailCancun.json`)
  contain only Cancun cases, so the ordinary legacy tier's `--network Prague`
  filter selects no case. They fail closed on that empty selection rather
  than being reported as a vacuous pass; Cancun itself is supported; the other three, under `InvalidBlocks/bcStateTests/`,
  are multiply-invalid fixtures whose pipe-separated expected-exception
  alternatives reflect their fill generator's check ordering (evmone tests
  the fee cap before intrinsic gas) and omit the specification's: the frozen
  EELS oracle validates intrinsic gas first and reports exactly the identity
  Jaune reports, on all three (see the per-tier `scripts/baseline-*.txt`).

  The five additional PASS→FAIL files are `stCreate2/RevertInCreateInInitCreate2Paris.json`,
  `stCreate2/create2collisionStorageParis.json`,
  `stExtCodeHash/dynamicAccountOverwriteEmpty_Paris.json`,
  `stRevertTest/RevertInCreateInInit_Paris.json`, and
  `stSStoreTest/InitCollisionParis.json`, all under `GeneralStateTests/`. Their
  ten Prague cases agree with EELS `e27f097` on replay of the original prestate,
  signed transactions and environment; their old header gas values disagree.
  All fixture and baseline bytes are preserved. The full run reports 2,973 PASS
  and 10 FAIL, with a raw RED verdict on exactly these five approved changes.
  The registered full-tier qualifier returns `QUALIFIED` after ten fresh
  original-input Prague replays agree with pinned EELS; this does not turn the
  raw gate into an all-PASS result. Historical legacy tiers use a separate
  restoration corpus and exact per-tier naming/order baselines, not this
  Prague qualification or a network-wide waiver. Their recorded FAIL rows are
  fixture or reference artifacts, each reviewed per row: expected-exception
  alternatives in a filler's check order, proof-of-work seals that Jaune does
  not check (NoProof), synthetic EIP-1283 Constantinople without an
  independent reference, the accepted London activation-gas correction, and a
  reconstructed terminal-total-difficulty lineage (see
  [`scripts/GATES.md`](scripts/GATES.md#the-historical-lane-goal-u10)).
  Strict EEST conformance for those forks is the historical lane's 100%.
  Any further classification change fails readiness acceptance. The separate
  historical LegacyTests restoration pin `41404287` is unmerged PR18 and has
  no Prague cases; it does not replace this corpus.

  **Why the storage-collision files are name-only stale, not Jaune defects
  (goal `jaune-historical-forks-v1`, U11c, 2026-10-19).** They expect a CREATE
  into an account with storage but zero nonce and no code to collide
  (EIP-7610). Primary sources, all public:
  [EIP-7610](https://github.com/ethereum/EIPs/blob/master/EIPS/eip-7610.md)
  is still Last Call and was removed from Glamsterdam's scope by EIPs PR
  #12189 (`f9976e68`, 2026-08-20), so it has never been part of any activated
  mainnet fork. Pinned EELS `e27f097` tests only nonce and code
  (`src/ethereum/forks/prague/state_tracker.py:281-289`, `account_deployable`);
  the storage clause was removed from every fork module by execution-specs PR
  #3417 (`2ce2191`, 2026-08-25: "declined ... no mainnet account has non-empty
  storage with empty code and nonce"). Production clients agree at their
  current releases: geth v1.17.8 `core/vm/evm.go:584-585` (removed by #35581,
  `1aea939a5`; before that PR #34718 had only hardcoded the 28 known accounts),
  Nethermind 2.2.0 `TransactionProcessor.cs:1858-1866` (#12935, `7a63aa02d`),
  Besu 26.10.0 `ContractCreationProcessor.java:122-123` ("storage alone does
  not block creation"), revm `journal/inner.rs:556` (Reth's
  `expected_failures.yaml:24-36` lists the EIP-7610 tests as unreachable),
  and Erigon v3.7.1 `tools/eest-spec-shards.yml:74-75,151-152` excludes these
  very fixtures. EIP-7610 records 28 mainnet accounts with that shape. Jaune
  follows the nonce-and-code collision rule in pinned EELS `e27f097`; the
  retained original-input replays establish agreement for these fixtures.

## Semantic integrity

Jaune closes the P0 semantic-integrity gaps identified in review — chain-ID
agreement, prestate/tip binding, wire-vs-freely-constructed transactions,
canonical state/structural representation, fail-closed era support before a
chain's earliest implemented fork, removal of non-fuel panic/partial paths,
and typed internal errors. See
[`scripts/report-integrity.md`](scripts/report-integrity.md) for the full
closure report.

- **Checked entry points are the recommended API.** `CheckedBlockChain` binds
  an executable snapshot to state with canonical storage (including explicit
  empty accounts in historical states), validated hash-linked/
  consecutively numbered retained history (sufficient for `BLOCKHASH`), and
  tip-state-root agreement; `ConfiguredChain` additionally validates a
  `ChainConfig`'s activation schedule and its chain-ID agreement with the
  snapshot, once. Repeated transitions and imports reuse these witnesses
  instead of recomputing a trie root on every call.
  `CanonicalBlock.ofRlp? : Bytes → Option CanonicalBlock` is the checked wire
  ingress. `CanonicalBlock`'s constructor is private, so the only route to a
  value is the evidence-taking smart constructor `CanonicalBlock.ofDecode`,
  which demands the strict decoder's own equation; a successful decode
  therefore proves both the strict outer-block decoder image and the exact
  `block.toRlpItem.toBytes = raw` round trip, so a hand-built
  `Block`/`Header`/`Transaction` cannot be certified through it.
- **Unchecked block and decode entry points remain** — `BlockChain.runBlock`,
  `BlockChain.runBlocks`, `BlockChain.runBlockAt`, `BlockChain.runCanonical`,
  and `rlpToBlock` — for callers and proof statements over raw `BlockChain`
  values. They validate configured chain-ID agreement and schedule usability
  up front, but do not by themselves carry or recompute the
  `CheckedBlockChain` / `ConfiguredChain` invariants above; build and store a
  `CheckedBlockChain` / `ConfiguredChain` once for repeated checked execution.
- **Configured execution fails closed** before a chain's earliest
  implemented era rather than assuming every schedule's first activation
  sits at timestamp zero; the failing call reports which era is unsupported
  as a typed `SupportError`, not a silent default.
- **Core semantics uses typed errors, not strings.**
  `ChainContextError`, `DecodeError`, `EvmError`, `TransactionValidationError`,
  `BlockValidationError`, and `InternalError` are the internal
  discriminants that producers construct directly; `String` remains only at
  external parsing/rendering/fixture-compatibility boundaries.
  [`scripts/check-integrity.sh`](scripts/check-integrity.sh) enforces this
  as a shrink-only gate over panic, raw bang operations, and stringly-typed
  semantic carriers in `Jaune.lean`'s import closure — see
  [`scripts/GATES.md`](scripts/GATES.md).

## What CI checks, and what it does not

Three workflows run against this repository. What each one covers is worth
stating exactly, because the badge above reports only the first of them.

- **`ci.yml` (every push and pull request)** runs four jobs.
  - *portability* runs the standard-library unit suite for the source
    manifest, read-only doctor, legacy/EEST/oracle bootstraps, malicious
    archive handling, and generator path/pin checks. These tests create only
    tiny synthetic Git repositories and fixture archives in their temporary
    workspace; they never download the EEST release or a complete legacy
    fixture corpus.
  - *hygiene* needs no toolchain. It runs
    [`scripts/check-hygiene.sh`](scripts/check-hygiene.sh) (source hygiene and
    the trust surface, against
    [`scripts/hygiene-allow.txt`](scripts/hygiene-allow.txt)),
    [`scripts/check-integrity.sh`](scripts/check-integrity.sh) (no panic, raw
    bang operation or stringly semantic carrier outside
    [`scripts/integrity-allow.txt`](scripts/integrity-allow.txt)),
    [`scripts/check-consumer-boundary.py`](scripts/check-consumer-boundary.py)
    (the execution modules and examples stay reachable and independent of
    Blanc and Creme), and
    [`scripts/check-assurance-manifest.py`](scripts/check-assurance-manifest.py)
    (the destination axiom rows and their manifest agree).
  - *build* runs the ordinary Lean build of every default target, so the
    examples and the destination axiom audit elaborate on every push. After
    the build, two gates that need nothing but the binary run in the same job:
    [`scripts/check-t8n.sh`](scripts/check-t8n.sh), which checks the `t8n`
    frontend byte-identical to goldens generated from the pinned conformance
    target and deterministic across two runs, and
    [`scripts/check-u256.sh`](scripts/check-u256.sh) over the word and hash
    primitives. Together they cost about a second.
  - *external-consumer* installs Jaune into a disposable package through an
    exact Git dependency on the pushed commit, builds that package, and
    verifies the installed identity with
    [`scripts/external-consumer.py`](scripts/external-consumer.py).
- **`smoke.yml` (every push and pull request)** classifies 174 files of the
  frozen legacy corpus against [`scripts/baseline-smoke.txt`](scripts/baseline-smoke.txt).
- **`nightly.yml` (daily, 07:00 UTC)** provisions both corpora and runs the
  full legacy tier (2,983 classifications against
  [`scripts/baseline-full.txt`](scripts/baseline-full.txt)) and the EEST BLS
  tier.

**The release-fixture lanes are not CI gates.** The headline result on this
page — 100% of the `tests@v21.0.3` blockchain-test fixtures in [Byzantium,
BPO2], 73,716/73,716 cases and 8,282/8,282 files — is produced by two runs of
[`scripts/check-mainnet.sh`](scripts/check-mainnet.sh)
(`--lane historical --suite hist-full` and `--suite full`), which run locally
against a release this repository does not vendor. A green badge attests to
the four `ci.yml` jobs above; it does not attest to that number. [`scripts/GATES.md`](scripts/GATES.md) is
the authoritative catalogue of which gate checks what, and where each runs.

The workflows intentionally use maintained major-version action tags
(`actions/checkout@v7`, `actions/setup-python@v7`, and
`leanprover/lean-action@v1`) instead of immutable commit SHAs. Review the
corresponding official action release notes before a tag update, and keep that
policy consistent within Jaune.

## Contact

Jaune is maintained by one person, [skbaek](https://github.com/skbaek)
(<seulkeebaek@gmail.com>). There is no team behind it and no service-level
promise; expect a reply within about a week.

Four things are actively wanted, in descending order of how much they are
wanted:

1. **A divergence.** If Jaune disagrees with a client, with
   [execution-specs](https://github.com/ethereum/execution-specs), or with your
   own implementation on any input, that is the most useful thing you can send.
   Open an issue with the input, the fork, and the pins. It does not matter
   whether the divergence turns out to be Jaune's fault — it has already been
   both ways.
2. **A claim that outruns its proof**, here or on the site. See
   [`SECURITY.md`](SECURITY.md).
3. **A workflow this does not fit.** If you looked at the `t8n` frontend and it
   could not slot into your differential or testing setup, the specific reason
   is worth more than a feature request.
4. **Patches**, which are welcome but not the bottleneck. There is no
   `CONTRIBUTING.md` yet; open an issue first and the shape of the change can
   be settled there.

Issues on this repository are read. So is the mail.
