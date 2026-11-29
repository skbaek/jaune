import Jaune.ChainStore
import Jaune.Run.RunCanonical

/-!
Fixture-only parent-relative terminal-total-difficulty routing. This exact
fixture label is outside protocol fork schedules and the public fork catalogue.
Checked execution, error identities and final fixture assertions stay in their
existing layers; this module adds only an immutable branch ledger.
-/

namespace Jaune

open Jaune

/-- Fixture syntax, distinct from protocol fork/schedule syntax. -/
inductive FixtureNetwork : Type
  | scheduled (spec : NetworkSpec)
  | arrowGlacierToParisAtTerminalTotalDifficulty
  deriving DecidableEq, Repr

namespace FixtureNetwork

def ofString? (label : String) : Option FixtureNetwork :=
  if label = "ArrowGlacierToParisAtDiffC0000" then some .arrowGlacierToParisAtTerminalTotalDifficulty
  else .scheduled <$> NetworkSpec.ofString? label

def toString : FixtureNetwork → String
  | .scheduled spec => spec.toString
  | .arrowGlacierToParisAtTerminalTotalDifficulty => "ArrowGlacierToParisAtDiffC0000"

instance : ToString FixtureNetwork := ⟨toString⟩

def forks : FixtureNetwork → List Fork
  | .scheduled spec => spec.forks
  | .arrowGlacierToParisAtTerminalTotalDifficulty => [.arrowGlacier, .paris]

def genesisFork : FixtureNetwork → Fork
  | .scheduled (.static f) => f
  | .scheduled (.transition t) => t.before
  | .arrowGlacierToParisAtTerminalTotalDifficulty => .arrowGlacier

end FixtureNetwork

/-- Observation of the actual checked parent lookup; fields are absent until
that stage is reached. No metadata or last-visited snapshot supplies a parent. -/
structure FixtureObserved (α : Type) : Type where
  decodedParentHash : Option Hash32
  parent : Option CheckedBlockChain
  outcome : Except ImportFailure (ImportOutcome α)

namespace FixtureObserved

def map (f : α → β) (observed : FixtureObserved α) : FixtureObserved β :=
  { observed with outcome := match observed.outcome with
    | .error failure => .error failure
    | .ok (.inr reason) => .ok (.inr reason)
    | .ok (.inl child) => .ok (.inl (f child)) }

end FixtureObserved

namespace FixtureClosure

/-- Diagnostic expectation status; unknown lexical tokens are not aliases. -/
inductive Expected : Type
  | absent
  | known (identities : List FixtureException)
  | unknown (detail : String)
  | malformed (detail : String)

inductive Behavior : Type
  | matched | rejectedValid | importedInvalid | operational | malformedExpectation
  deriving DecidableEq, BEq

inductive Identity : Type
  | notApplicable | matched | unparsedExpected | unmappedActual | mismatch | malformedExpected
  deriving DecidableEq, BEq

structure Score : Type where
  behavior : Behavior
  identity : Identity

def identityFor (expected : List FixtureException) (rejection : BlockRejection) : Identity :=
  match FixtureException.ofBlockRejection rejection with
  | none => .unmappedActual
  | some actual => if expected.contains actual then .matched else .mismatch

/-- The explicit diagnostic policy. It never turns a naming gap into strict
success, and only typed behavioral agreement may continue a case. -/
def score (expected : Expected)
    (outcome : Except ImportFailure (ImportOutcome α)) : Score :=
  match expected, outcome with
  | .malformed _, _ => ⟨.malformedExpectation, .malformedExpected⟩
  | _, .error _ => ⟨.operational, .notApplicable⟩
  | .absent, .ok (.inl _) => ⟨.matched, .notApplicable⟩
  | .absent, .ok (.inr _) => ⟨.rejectedValid, .notApplicable⟩
  | .known _, .ok (.inl _) | .unknown _, .ok (.inl _) =>
      ⟨.importedInvalid, .notApplicable⟩
  | .known identities, .ok (.inr rejection) => ⟨.matched, identityFor identities rejection⟩
  | .unknown _, .ok (.inr _) => ⟨.matched, .unparsedExpected⟩

def Score.mayContinue (score : Score) : Bool := score.behavior == .matched

def Score.strictAccepted (score : Score) : Bool :=
  score.mayContinue && (score.identity == .matched || score.identity == .notApplicable)

def Expected.wellFormedPresent : Expected → Prop
  | .known _ | .unknown _ => True
  | .absent | .malformed _ => False

/-- One quantified policy law: only an expected-valid checked import or a
well-formed expected-invalid typed rejection can advance. Operational,
behavioral and malformed-expectation failures cannot advance. -/
theorem score_continue_iff (expected : Expected)
    (outcome : Except ImportFailure (ImportOutcome α)) :
    (score expected outcome).mayContinue = true ↔
      (∃ child, expected = .absent ∧ outcome = .ok (.inl child)) ∨
      (expected.wellFormedPresent ∧ ∃ rejection, outcome = .ok (.inr rejection)) := by
  cases expected <;> cases outcome with
  | error failure => simp [score, Score.mayContinue, Expected.wellFormedPresent]; rfl
  | ok value => cases value <;> simp [score, Score.mayContinue, Expected.wellFormedPresent] <;> rfl

end FixtureClosure

namespace FixtureTerminalTotalDifficulty

/-- The threshold of the one supported fixture label, not mainnet fork data. -/
def threshold : Nat := 786432

inductive Phase : Type
  | preTerminal
  | terminalProofOfWork
  | proofOfStake
  deriving DecidableEq, Repr

/-- One complete branch record. TD and phase cannot drift from a second map. -/
structure Entry : Type where
  chain : CheckedBlockChain
  totalDifficulty : Nat
  phase : Phase

private def phaseFork : Phase → Fork
  | .preTerminal => .arrowGlacier
  | .terminalProofOfWork | .proofOfStake => .paris

/-- Only original low-TD PoW genesis is an admitted anchor for this label. -/
def GenesisAdmitted (g : CheckedBlockChain) : Prop :=
  g.tip.header.number = 0 ∧ 0 < g.tip.header.difficulty ∧ g.tip.header.difficulty < threshold

private def genesisEntry (g : CheckedBlockChain) : Entry :=
  ⟨g, g.tip.header.difficulty, .preTerminal⟩

/-- Recurrence reads only the selected parent's total and the checked child. -/
private def nextEntry (parent : Entry) (child : CheckedBlockChain) : Entry :=
  match parent.phase with
  | .preTerminal =>
    let td := parent.totalDifficulty + child.tip.header.difficulty
    ⟨child, td, if threshold ≤ td then .terminalProofOfWork else .preTerminal⟩
  | .terminalProofOfWork | .proofOfStake => ⟨child, parent.totalDifficulty, .proofOfStake⟩

/-- Proof-only provenance. Every step names the actual accepted static checked
import, including its parent, canonical envelope and selected fork. -/
inductive Origin (genesis : CheckedBlockChain) : Entry → Prop
  | genesis (h : GenesisAdmitted genesis) : Origin genesis (genesisEntry genesis)
  | step {parent : Entry} {cb : CanonicalBlock} {child : BlockChain}
      (previous : Origin genesis parent)
      (imported : BlockChain.runCanonical
        (ChainConfig.single parent.chain.val.chainId (phaseFork parent.phase)) (phaseFork parent.phase) parent.chain.val cb =
        .ok (.inl child)) :
      Origin genesis (nextEntry parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) imported))

private theorem nextEntry_phase_bounds (parent : Entry) (child : CheckedBlockChain)
    (h : match parent.phase with
      | .preTerminal => parent.totalDifficulty < threshold
      | .terminalProofOfWork | .proofOfStake => threshold ≤ parent.totalDifficulty) :
    match (nextEntry parent child).phase with
    | .preTerminal => (nextEntry parent child).totalDifficulty < threshold
    | .terminalProofOfWork | .proofOfStake => threshold ≤ (nextEntry parent child).totalDifficulty := by
  cases hp : parent.phase with
  | preTerminal =>
    simp only [nextEntry, hp]
    by_cases ht : threshold ≤ parent.totalDifficulty + child.tip.header.difficulty
    · simp only [ite_eq_left ht]; exact ht
    · simp only [ite_eq_right ht]; omega
  | terminalProofOfWork => simpa only [nextEntry, hp] using h
  | proofOfStake => simpa only [nextEntry, hp] using h

/-- Phase bounds follow the admitted origin; high TD alone is no origin. -/
theorem origin_phase_bounds {g : CheckedBlockChain} {entry : Entry}
    (h : Origin g entry) :
    match entry.phase with
    | .preTerminal => entry.totalDifficulty < threshold
    | .terminalProofOfWork | .proofOfStake => threshold ≤ entry.totalDifficulty := by
  induction h with
  | genesis h => exact h.2.2
  | @step parent cb child previous imported ih =>
    exact nextEntry_phase_bounds parent _ ih

/-- The child snapshot is exactly the checked import's witness. -/
private theorem nextEntry_chain (parent : Entry) (child : CheckedBlockChain) :
    (nextEntry parent child).chain = child := by
  cases hp : parent.phase <;> simp [nextEntry, hp]

private theorem nextEntry_pre (parent : Entry) (child : CheckedBlockChain)
    (h : parent.phase = .preTerminal) :
    (nextEntry parent child).totalDifficulty = parent.totalDifficulty + child.tip.header.difficulty ∧
    ((nextEntry parent child).phase = .terminalProofOfWork ↔
      threshold ≤ parent.totalDifficulty + child.tip.header.difficulty) := by
  simp [nextEntry, h]

private theorem nextEntry_post (parent : Entry) (child : CheckedBlockChain)
    (h : parent.phase ≠ .preTerminal) :
    (nextEntry parent child).totalDifficulty = parent.totalDifficulty ∧
      (nextEntry parent child).phase = .proofOfStake := by
  cases hp : parent.phase <;> simp_all [nextEntry]

private theorem nextEntry_terminal (parent : Entry) (child : CheckedBlockChain)
    (h : (nextEntry parent child).phase = .terminalProofOfWork) :
    parent.phase = .preTerminal ∧
      threshold ≤ parent.totalDifficulty + child.tip.header.difficulty := by
  cases hp : parent.phase <;> simp_all [nextEntry]

/-- The pre-terminal child has exactly the threshold-selected phase. -/
theorem step_preTerminal (parent : Entry) (child : CheckedBlockChain)
    (h : parent.phase = .preTerminal) :
    (nextEntry parent child).totalDifficulty = parent.totalDifficulty + child.tip.header.difficulty ∧
    ((nextEntry parent child).phase = .terminalProofOfWork ↔
      threshold ≤ parent.totalDifficulty + child.tip.header.difficulty) ∧
    ((nextEntry parent child).phase = .preTerminal ↔
      parent.totalDifficulty + child.tip.header.difficulty < threshold) ∧
    phaseFork parent.phase = .arrowGlacier := by
  obtain ⟨htd, hterminal⟩ := nextEntry_pre parent child h
  refine ⟨htd, hterminal, ?_, ?_⟩
  · simp [nextEntry, h]
  · simp [phaseFork, h]

/-- Terminal PoW and PoS parents select Paris, retain TD and remain PoS. -/
theorem step_postTerminal (parent : Entry) (child : CheckedBlockChain)
    (h : parent.phase ≠ .preTerminal) :
    (nextEntry parent child).totalDifficulty = parent.totalDifficulty ∧
    (nextEntry parent child).phase = .proofOfStake ∧ phaseFork parent.phase = .paris := by
  obtain ⟨htd, hphase⟩ := nextEntry_post parent child h
  refine ⟨htd, hphase, ?_⟩
  cases hp : parent.phase <;> simp_all [phaseFork]

/-- A terminal entry records an actual accepted Arrow Glacier crossing from
an origin-proven parent below the threshold. -/
theorem origin_terminal_crossing {g : CheckedBlockChain} {entry : Entry}
    (h : Origin g entry) (phase : entry.phase = .terminalProofOfWork) :
    ∃ (parent : Entry) (cb : CanonicalBlock) (child : BlockChain)
      (accepted : BlockChain.runCanonical
        (ChainConfig.single parent.chain.val.chainId (phaseFork parent.phase)) (phaseFork parent.phase) parent.chain.val cb =
        .ok (.inl child)),
      Origin g parent ∧ parent.phase = .preTerminal ∧ parent.totalDifficulty < threshold ∧
      threshold ≤ parent.totalDifficulty + cb.block.header.difficulty ∧
      entry = nextEntry parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) accepted) := by
  cases h with
  | genesis hg => cases phase
  | @step parent cb child previous imported =>
    obtain ⟨hp, ht⟩ := nextEntry_terminal parent _ phase
    have hb := origin_phase_bounds previous
    rw [hp] at hb
    exact ⟨parent, cb, child, imported, previous, hp, hb, ht, rfl⟩

/-- A PoS descendant must reach a real terminal PoW ancestor through accepted
Paris imports. This is proof-only lineage, not a second runtime ledger. -/
inductive ParisLineage (g : CheckedBlockChain) : Entry → Prop
  | terminal {entry : Entry} (origin : Origin g entry)
      (phase : entry.phase = .terminalProofOfWork) : ParisLineage g entry
  | step {parent : Entry} {cb : CanonicalBlock} {child : BlockChain}
      (previous : ParisLineage g parent) (post : parent.phase ≠ .preTerminal)
      (imported : BlockChain.runCanonical
        (ChainConfig.single parent.chain.val.chainId (phaseFork parent.phase)) (phaseFork parent.phase) parent.chain.val cb =
        .ok (.inl child)) :
      ParisLineage g (nextEntry parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) imported))

/-- No post-terminal origin can be manufactured by merely setting TD high. -/
theorem origin_paris_lineage {g : CheckedBlockChain} {entry : Entry}
    (h : Origin g entry) : entry.phase ≠ .preTerminal → ParisLineage g entry := by
  induction h with
  | genesis hg => simp [genesisEntry]
  | @step parent cb child previous imported ih =>
    intro post
    by_cases hp : parent.phase = .preTerminal
    · have terminal : (nextEntry parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) imported)).phase =
          .terminalProofOfWork := by
        simp only [nextEntry, hp] at post ⊢
        split <;> simp_all
      exact .terminal (.step previous imported) terminal
    · exact .step (ih hp) hp imported

/-- Static checked import preserves chain identity without a second check. -/
private theorem import_chainId {parent : Entry} {cb : CanonicalBlock} {child : BlockChain}
    (h : BlockChain.runCanonical
      (ChainConfig.single parent.chain.val.chainId (phaseFork parent.phase)) (phaseFork parent.phase) parent.chain.val cb =
      .ok (.inl child)) :
    (CheckedBlockChain.ofRunCanonical (parent := parent.chain) h).val.chainId = parent.chain.val.chainId := by
  have run := (BlockChain.runCanonical_single_accepts_iff.mp h).2
  obtain ⟨_, _, _, _, _, chainId⟩ := BlockChain.runBlock_eq_ok run
  exact chainId

theorem origin_chainId {g : CheckedBlockChain} {entry : Entry}
    (h : Origin g entry) : entry.chain.val.chainId = g.val.chainId := by
  induction h with
  | genesis hg => rfl
  | @step parent cb child previous imported ih =>
    rw [nextEntry_chain]
    exact (import_chainId imported).trans ih

/-- Computational structural equality, kept local to fixture ingress. -/
private def headerDecidableEq : DecidableEq Header := by
  intro a b
  cases a
  cases b
  simp only [Header.mk.injEq]
  infer_instance

/-- Only genesis and successful checked imports can populate this ledger. -/
structure Store : Type where
  private mk ::
  private entries : Std.TreeMap Hash32 Entry compare
  private valid : ∃ g, GenesisAdmitted g ∧
    ∀ key entry, entries[key]? = some entry →
      key = entry.chain.tipHash ∧ Origin g entry

namespace Store

def find? (store : Store) (key : Hash32) : Option Entry := store.entries[key]?

def init (genesis : CheckedBlockChain) (h : GenesisAdmitted genesis) : Store :=
  ⟨(∅ : Std.TreeMap Hash32 Entry compare).insert genesis.tipHash (genesisEntry genesis), by
    refine ⟨genesis, h, ?_⟩
    intro key entry he
    rw [Std.TreeMap.getElem?_insert] at he
    split at he
    · have hk : genesis.tipHash = key := Std.compare_eq_iff_eq.mp ‹_›
      cases Option.some.inj he
      exact ⟨hk.symm, .genesis h⟩
    · simp at he⟩

/-- Every visible entry retains admitted-genesis import provenance. -/
theorem find_origin (store : Store) (h : store.find? key = some entry) :
    ∃ g, GenesisAdmitted g ∧ Origin g entry := by
  obtain ⟨g, hg, hv⟩ := store.valid
  exact ⟨g, hg, (hv key entry h).2⟩

theorem find_key (store : Store) (h : store.find? key = some entry) :
    key = entry.chain.tipHash := by
  obtain ⟨g, hg, hv⟩ := store.valid
  exact (hv key entry h).1

theorem find_phase_bounds (store : Store) (h : store.find? key = some entry) :
    match entry.phase with
    | .preTerminal => entry.totalDifficulty < threshold
    | .terminalProofOfWork | .proofOfStake => threshold ≤ entry.totalDifficulty := by
  obtain ⟨g, _, ho⟩ := store.find_origin h
  exact origin_phase_bounds ho

private def insertAccepted (store : Store) {key : Hash32} {parent : Entry}
    (found : store.find? key = some parent) {cb : CanonicalBlock} {child : BlockChain}
    (imported : BlockChain.runCanonical
      (ChainConfig.single parent.chain.val.chainId (phaseFork parent.phase)) (phaseFork parent.phase) parent.chain.val cb =
      .ok (.inl child)) : Store :=
  let entry := nextEntry parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) imported)
  ⟨store.entries.insert entry.chain.tipHash entry, by
    obtain ⟨g, hg, hv⟩ := store.valid
    refine ⟨g, hg, ?_⟩
    intro hash value he
    rw [Std.TreeMap.getElem?_insert] at he
    split at he
    · have hk : entry.chain.tipHash = hash := Std.compare_eq_iff_eq.mp ‹_›
      cases Option.some.inj he
      exact ⟨hk.symm, .step (hv key parent found).2 imported⟩
    · exact hv hash value he⟩

private theorem insertAccepted_lookup (store : Store) {key : Hash32} {parent : Entry}
    (found : store.find? key = some parent) {cb : CanonicalBlock} {child : BlockChain}
    (imported : BlockChain.runCanonical
      (ChainConfig.single parent.chain.val.chainId (phaseFork parent.phase)) (phaseFork parent.phase) parent.chain.val cb =
      .ok (.inl child)) (hash : Hash32) :
    (Store.insertAccepted store found imported).find? hash =
      if (nextEntry parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) imported)).chain.tipHash = hash
      then some (nextEntry parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) imported))
      else store.find? hash := by
  simp only [insertAccepted, find?, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]

/-- The original branch anchor is stored with its actual difficulty. -/
theorem init_entry (genesis : CheckedBlockChain) (h : GenesisAdmitted genesis) :
    (init genesis h).find? genesis.tipHash = some (genesisEntry genesis) := by
  simp [init, find?]

/-- Installing the same complete entry twice changes no observable lookup.
This deliberately says nothing about the balancing-tree representation. -/
private theorem overwrite_lookup (entries : Std.TreeMap Hash32 Entry compare)
    (entry : Entry) (hash : Hash32) :
    ((entries.insert entry.chain.tipHash entry).insert entry.chain.tipHash entry)[hash]? =
      (entries.insert entry.chain.tipHash entry)[hash]? := by
  simp only [Std.TreeMap.getElem?_insert]
  split <;> rfl

/-- Final lookup retains the existing operational miss, never a scorable verdict. -/
def findLast (store : Store) (hash : Hash32) : Except ImportFailure CheckedBlockChain :=
  ((store.find? hash).map Entry.chain).toExcept
    (.harness (.text s!"lastblockhash = {hash} names no imported snapshot"))

end Store

/-- The same supplied genesis anchors every entry, rather than a separate
existential anchor being chosen independently for each lookup. -/
def Valid (genesis : CheckedBlockChain) (store : Store) : Prop :=
  GenesisAdmitted genesis ∧ ∀ key entry, store.find? key = some entry →
    key = entry.chain.tipHash ∧ Origin genesis entry

theorem Store.valid_exists (store : Store) : ∃ genesis, Valid genesis store :=
  store.valid

theorem Store.init_valid (genesis : CheckedBlockChain) (h : GenesisAdmitted genesis) :
    Valid genesis (Store.init genesis h) := by
  refine ⟨h, ?_⟩
  intro key entry he
  change ((∅ : Std.TreeMap Hash32 Entry compare).insert
    genesis.tipHash (genesisEntry genesis))[key]? = some entry at he
  rw [Std.TreeMap.getElem?_insert] at he
  split at he
  · have hk : genesis.tipHash = key := Std.compare_eq_iff_eq.mp ‹_›
    cases Option.some.inj he
    exact ⟨hk.symm, .genesis h⟩
  · simp at he

/-- The header read before parent selection comes from the original bytes. -/
def StructuralHeader (raw : Bytes) (header : Header) : Prop :=
  ∃ headerBlt tail, Bytes.toRlpItem? raw = some (.list (headerBlt :: tail)) ∧
    headerBlt.toExceptHeader = .ok header

/-- Acceptance binds original-byte decoding, parent lookup, selected rules,
canonical normalization and the actual checked import in one erased witness. -/
inductive Faithful (store : Store) (raw : Bytes) : CheckedBlockChain → Store → Prop
  | imported {header : Header} {parent : Entry} {rules : ForkRules}
      {block canon : Block} {hash canonHash : Hash32} {chain : BlockChain}
      (structural : StructuralHeader raw header)
      (found : store.find? header.parentHash = some parent)
      (selected : (phaseFork parent.phase).rules = .ok rules)
      (decoded : rlpToBlockTypedAt rules raw = .ok (block, hash))
      (sameHeader : block.header = header)
      (normalized : rlpToBlock block.toRlpItem.toBytes = .ok (canon, canonHash))
      (sameNormalized : canon.header = block.header)
      (accepted : BlockChain.runCanonical
        (ChainConfig.single parent.chain.val.chainId (phaseFork parent.phase)) (phaseFork parent.phase) parent.chain.val
        (CanonicalBlock.ofDecode normalized) = .ok (.inl chain)) :
      Faithful store raw (CheckedBlockChain.ofRunCanonical (parent := parent.chain) accepted)
        (Store.insertAccepted store found accepted)

/-- No caller can construct an accepted child independently of its atomic next ledger. -/
structure Accepted (store : Store) (raw : Bytes) : Type where
  private mk ::
  child : CheckedBlockChain
  next : Store
  faithful : Faithful store raw child next

private def missingParent (hash : Hash32) : BlockRejection :=
  if hash = 0 then .block (.unknownParentZero (.text
    "parent hash is the all-zero hash, which names no block"))
  else .block (.unknownParent (.text s!"parent hash = {hash} names no imported snapshot"))

/-- The only body/import producer. Parent selection precedes fork-relative body
checks. Full structural equality guards fail closed if normalization could ever
change the header that selected the parent; they never switch parent or fork. -/
private def importBody (store : Store) (raw : Bytes) (header : Header)
    (parent : Entry) (structural : StructuralHeader raw header)
    (found : store.find? header.parentHash = some parent) :
    Except ImportFailure (ImportOutcome (Accepted store raw)) :=
  letI := headerDecidableEq
  match selected : (phaseFork parent.phase).rules with
  | .error reason => .error (.support reason)
  | .ok rules =>
    match decoded : rlpToBlockTypedAt rules raw with
    | .error reason => .ok (.inr (.decode reason))
    | .ok (block, _) =>
      if sameHeader : block.header = header then
        match normalized : rlpToBlock block.toRlpItem.toBytes with
        | .error _ => .error (.internal (.assertion (.text
          "normalised fixture block does not strictly re-decode")))
        | .ok (canon, _) =>
          if sameNormalized : canon.header = block.header then
            match accepted : BlockChain.runCanonical
              (ChainConfig.single parent.chain.val.chainId (phaseFork parent.phase)) (phaseFork parent.phase) parent.chain.val
                (CanonicalBlock.ofDecode normalized) with
            | .error failure => .error failure
            | .ok (.inr reason) => .ok (.inr reason)
            | .ok (.inl _) =>
              .ok (.inl ⟨CheckedBlockChain.ofRunCanonical (parent := parent.chain) accepted,
                Store.insertAccepted store found accepted,
                .imported structural found selected decoded sameHeader normalized sameNormalized accepted⟩)
          else .error (.internal (.assertion (.text
            "normalised fixture block changed the selected header")))
      else .error (.internal (.assertion (.text
        "strict fixture body decode changed the selected header")))

/-- Structural header decode, exact parent lookup, phase-selected body decode,
then the existing static checked importer. Existing typed channels are retained. -/
def evaluateObserved (store : Store) (raw : Bytes) :
    FixtureObserved (Accepted store raw) :=
  match outer : Bytes.toRlpItem? raw with
  | none => ⟨none, none, .ok (.inr (.decode
      (DecodeError.structure "block RLP" "cannot decode the outer RLP item")))⟩
  | some (.list (headerBlt :: tail)) =>
    match decodedHeader : headerBlt.toExceptHeader with
    | .error reason => ⟨none, none, .ok (.inr (.decode reason))⟩
    | .ok header =>
      match found : store.find? header.parentHash with
      | none => ⟨some header.parentHash, none, .ok (.inr (missingParent header.parentHash))⟩
      | some parent => ⟨some header.parentHash, some parent.chain,
          importBody store raw header parent ⟨headerBlt, tail, outer, decodedHeader⟩ found⟩
  | some _ => ⟨none, none, .ok (.inr (.decode (DecodeError.structure "block"
      "expected [header, transactions, ommers, withdrawals] lists")))⟩

/-- The old typed API erases observations from the sole execution path. -/
def evaluate (store : Store) (raw : Bytes) :
    Except ImportFailure (ImportOutcome (Accepted store raw)) :=
  (evaluateObserved store raw).outcome

/-- Exact erasure to the prior evaluator expression, including equations used
by Faithful. This statement is a specification, not a second executable path. -/
theorem evaluateObserved_erases (store : Store) (raw : Bytes) :
    (evaluateObserved store raw).outcome =
    match outer : Bytes.toRlpItem? raw with
    | none => .ok (.inr (.decode
        (DecodeError.structure "block RLP" "cannot decode the outer RLP item")))
    | some (.list (headerBlt :: tail)) =>
      match decodedHeader : headerBlt.toExceptHeader with
      | .error reason => .ok (.inr (.decode reason))
      | .ok header =>
        match found : store.find? header.parentHash with
        | none => .ok (.inr (missingParent header.parentHash))
        | some parent => importBody store raw header parent
            ⟨headerBlt, tail, outer, decodedHeader⟩ found
    | some _ => .ok (.inr (.decode (DecodeError.structure "block"
        "expected [header, transactions, ommers, withdrawals] lists"))) := by
  unfold evaluateObserved
  split
  · rfl
  · split
    · rfl
    · split <;> rfl
  · rfl

/-- Acceptance certifies original-body decoding and checked import under the
same phase-selected fork, with the selected header retained at the child tip. -/
theorem accepted_selected_decode_import {store : Store} {raw : Bytes}
    (result : Accepted store raw) :
    ∃ (header : Header) (parent : Entry) (rules : ForkRules)
      (block canon : Block) (hash canonHash : Hash32) (chain : BlockChain)
      (normalized : rlpToBlock block.toRlpItem.toBytes = .ok (canon, canonHash))
      (accepted : BlockChain.runCanonical
        (ChainConfig.single parent.chain.val.chainId (phaseFork parent.phase)) (phaseFork parent.phase) parent.chain.val
        (CanonicalBlock.ofDecode normalized) = .ok (.inl chain)),
      StructuralHeader raw header ∧ store.find? header.parentHash = some parent ∧
      (phaseFork parent.phase).rules = .ok rules ∧
      rlpToBlockTypedAt rules raw = .ok (block, hash) ∧
      block.header = header ∧ canon.header = header ∧
      result.child = CheckedBlockChain.ofRunCanonical (parent := parent.chain) accepted ∧
      result.child.tip = canon := by
  obtain ⟨child, next, faithful⟩ := result
  cases faithful with
  | @imported header parent rules block canon hash canonHash chain structural found
      selected decoded sameHeader normalized sameNormalized accepted =>
    exact ⟨header, parent, rules, block, canon, hash, canonHash, chain,
      normalized, accepted, structural, found, selected, decoded, sameHeader,
      sameNormalized.trans sameHeader, rfl, rfl⟩

/-- The atomic next Store preserves any supplied valid genesis anchor. -/
theorem accepted_preserves_valid {genesis : CheckedBlockChain} {store : Store}
    {raw : Bytes} (result : Accepted store raw) (valid : Valid genesis store) :
    Valid genesis result.next := by
  obtain ⟨child, next, faithful⟩ := result
  cases faithful with
  | @imported header parent rules block canon hash canonHash chain structural found
      selected decoded sameHeader normalized sameNormalized accepted =>
    refine ⟨valid.1, ?_⟩
    intro key entry he
    change (store.entries.insert
      (nextEntry parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) accepted)).chain.tipHash
      (nextEntry parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) accepted)))[key]? = some entry at he
    rw [Std.TreeMap.getElem?_insert] at he
    split at he
    · have hk : (nextEntry parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) accepted)).chain.tipHash =
          key := Std.compare_eq_iff_eq.mp ‹_›
      cases Option.some.inj he
      exact ⟨hk.symm, .step (valid.2 _ _ found).2 accepted⟩
    · exact valid.2 key entry he

theorem evaluate_preserves_valid {genesis : CheckedBlockChain} {store : Store}
    {raw : Bytes} {result : Accepted store raw} (valid : Valid genesis store)
    (_evaluated : evaluate store raw = .ok (.inl result)) :
    Valid genesis result.next := accepted_preserves_valid result valid

/-- Every accepted update derives the complete child entry solely from the
selected parent, preserves all other keys, and never adds difficulty after TTD. -/
theorem accepted_recurrence {store : Store} {raw : Bytes}
    (result : Accepted store raw) :
    ∃ parent : Entry,
      store.find? result.child.tip.header.parentHash = some parent ∧
      result.next.find? result.child.tipHash = some (nextEntry parent result.child) ∧
      (∀ hash, hash ≠ result.child.tipHash →
        result.next.find? hash = store.find? hash) ∧
      (parent.phase = .preTerminal →
        (nextEntry parent result.child).totalDifficulty = parent.totalDifficulty + result.child.tip.header.difficulty ∧
        ((nextEntry parent result.child).phase = .terminalProofOfWork ↔
          threshold ≤ parent.totalDifficulty + result.child.tip.header.difficulty)) ∧
      (parent.phase ≠ .preTerminal →
        (nextEntry parent result.child).totalDifficulty = parent.totalDifficulty ∧
        (nextEntry parent result.child).phase = .proofOfStake) := by
  obtain ⟨child, next, faithful⟩ := result
  cases faithful with
  | @imported header parent rules block canon hash canonHash chain structural found
      selected decoded sameHeader normalized sameNormalized accepted =>
    refine ⟨parent, ?_, ?_, ?_, nextEntry_pre parent _, nextEntry_post parent _⟩
    · change store.find? canon.header.parentHash = some parent
      rw [sameNormalized, sameHeader]
      exact found
    · rw [Store.insertAccepted_lookup, nextEntry_chain]
      simp
    · intro key hk
      rw [Store.insertAccepted_lookup, nextEntry_chain]
      exact ite_eq_right (Ne.symm hk)

/-- Reinstalling exactly the accepted complete entry is lookup-idempotent.
It does not re-evaluate a candidate against a potentially changed parent. -/
theorem accepted_overwrite_lookup {store : Store} {raw : Bytes}
    (result : Accepted store raw) (hash : Hash32) :
    ∃ entry : Entry, result.next.find? result.child.tipHash = some entry ∧
      entry.chain = result.child ∧
      (result.next.entries.insert result.child.tipHash entry)[hash]? =
        result.next.find? hash := by
  obtain ⟨child, next, faithful⟩ := result
  cases faithful with
  | @imported header parent rules block canon blockHash canonHash chain structural found
      selected decoded sameHeader normalized sameNormalized accepted =>
    let entry := nextEntry parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) accepted)
    refine ⟨entry, ?_, nextEntry_chain _ _, ?_⟩
    · rw [Store.insertAccepted_lookup, nextEntry_chain]
      simp [entry]
    · change ((store.entries.insert entry.chain.tipHash entry).insert
        (CheckedBlockChain.ofRunCanonical (parent := parent.chain) accepted).tipHash entry)[hash]? =
          (store.entries.insert entry.chain.tipHash entry)[hash]?
      rw [← nextEntry_chain parent (CheckedBlockChain.ofRunCanonical (parent := parent.chain) accepted)]
      exact Store.overwrite_lookup store.entries entry hash

/-- Apply only the admitted original-genesis contract after shared fixture
canonicality/hash/prestate validation has built the checked snapshot. -/
def init (genesis : CheckedBlockChain) : Except ImportFailure Store :=
  letI : Decidable (GenesisAdmitted genesis) := by
    unfold GenesisAdmitted
    infer_instance
  if h : GenesisAdmitted genesis then .ok (Store.init genesis h)
  else .error (.harness (.text
    "TTD fixture genesis requires number zero and nonzero difficulty below 786432"))

/-- Successful initialization certifies this exact supplied genesis and entry. -/
theorem init_valid {genesis : CheckedBlockChain} {store : Store}
    (initialized : init genesis = .ok store) :
    Valid genesis store ∧
      store.find? genesis.tipHash = some (genesisEntry genesis) := by
  unfold init at initialized
  split at initialized
  · cases Except.ok.inj initialized
    exact ⟨Store.init_valid _ _, Store.init_entry _ _⟩
  · simp at initialized

/-- Failure or rejection cannot mutate any part of the ledger. -/
def adopt (store : Store) {raw : Bytes} :
    Except ImportFailure (ImportOutcome (Accepted store raw)) → Store
  | .ok (.inl accepted) => accepted.next
  | .ok (.inr _) | .error _ => store

theorem adopt_error (store : Store) (raw : Bytes) (failure : ImportFailure) :
    adopt store (raw := raw) (.error failure) = store := rfl

theorem adopt_rejected (store : Store) (raw : Bytes) (reason : BlockRejection) :
    adopt store (raw := raw) (.ok (.inr reason)) = store := rfl

end FixtureTerminalTotalDifficulty
end Jaune
