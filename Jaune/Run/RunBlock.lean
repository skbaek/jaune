import Jaune.Transaction

/-!
# The block function and its fold

`BlockChain.runBlock` is the one executable function of the block level (goal
`jaune-adequacy-and-names-v1`, A1): the configuration's chain identity is checked
against the parent, the schedule selects the block's fork, and the scheduled
transition runs, with every failure on one flat typed channel, `RunError`.
`BlockChain.runBlocks` folds it over a list of blocks.

The text renderer `RunError.render` is in `Jaune.Run.RunBlockFacts` for
fixtures and other diagnostic consumers.
-/

namespace Jaune

namespace BlockChain

/-- Why `runBlock` failed. `rules` is the configured context: a chain identity
that does not match the parent (`rules (.context (.chainIdMismatch ..))`), an
unusable schedule, a block outside the supported era, or a failed ommer lookup.
`block` is the transition's own verdict on the candidate. -/
inductive RunError : Type
  | rules (e : RulesLookupError)
  | block (e : TransitionError)

/-- The block function: check the configuration's chain identity against the
parent, select the fork the block's number and timestamp reach, and run the
scheduled transition, flattening its two failure channels into `RunError`. -/
def runBlock (cfg : ChainConfig) (parent : BlockChain) (block : Block) :
    Except RunError BlockChain := do
  Except.mapError (RunError.rules ∘ RulesLookupError.context) (cfg.checkChainId parent)
  let fork ← Except.mapError RunError.rules
    (cfg.forkAt block.header.number block.header.timestamp)
  match BlockChain.runBlockAt cfg fork parent block with
  | .error e => .error (.rules e)
  | .ok r => r.mapError RunError.block

/-- The block function folded over a list of blocks, from `start`, stopping at
the first failure. -/
def runBlocks (cfg : ChainConfig) (start : BlockChain) (blocks : List Block) :
    Except RunError BlockChain :=
  blocks.foldlM (runBlock cfg) start

/-! ## The block function -/

/-- `runBlock` succeeds exactly when the chain identity matches, the schedule
selects a fork, and the scheduled transition under that fork succeeds. -/
theorem runBlock_eq_ok_iff {cfg : ChainConfig} {parent post : BlockChain} {block : Block} :
    runBlock cfg parent block = .ok post ↔
      cfg.checkChainId parent = .ok () ∧
        ∃ fork, cfg.forkAt block.header.number block.header.timestamp = .ok fork ∧
          BlockChain.runBlockAt cfg fork parent block = .ok (.ok post) := by
  unfold runBlock
  cases hc : cfg.checkChainId parent with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok u =>
    cases u
    cases hf : cfg.forkAt block.header.number block.header.timestamp with
    | error e => simp [Except.mapError, bind, Except.bind]
    | ok fork =>
      simp only [Except.mapError, bind, Except.bind, true_and, Except.ok.injEq,
        exists_eq_left']
      cases hs : BlockChain.runBlockAt cfg fork parent block with
      | error e => simp
      | ok r => cases r <;> simp

/-- Under a single-fork configuration the fork lookup always succeeds with that
fork, so `runBlock` is the chain-identity check followed by the static typed
transition. -/
theorem runBlock_single (chainId : UInt64) (fork : Fork) (parent : BlockChain) (block : Block) :
    runBlock (ChainConfig.single chainId fork) parent block =
      if chainId = parent.chainId then
        (BlockChain.runBlockWith id fork parent block
          (fun _ => checkBlockOmmers fork.ruleSet parent block.header block.ommers)).mapError RunError.block
      else
        .error (.rules (.context (.chainIdMismatch chainId parent.chainId))) := by
  unfold runBlock
  simp only [ChainConfig.single_forkAt, Except.mapError, bind, Except.bind]
  rw [BlockChain.runBlockAt_single]
  by_cases h : chainId = parent.chainId <;>
    simp [ChainConfig.checkChainId, ChainConfig.single, h]

/-- A successful block run passed header validation under the fork the schedule
selects, appended the block to the parent's window, committed to the header's
state root, and kept the parent's chain identity. -/
theorem runBlock_eq_ok {cfg : ChainConfig} {parent post : BlockChain} {block : Block}
    (h : runBlock cfg parent block = .ok post) :
    ∃ fork, cfg.forkAt block.header.number block.header.timestamp = .ok fork ∧
      validateHeader fork.ruleSet parent block.header = .ok () ∧
      post.window = advanceWindow parent.window block ∧
      post.state.root = block.header.stateRoot ∧ post.chainId = parent.chainId := by
  obtain ⟨_, fork, hf, hs⟩ := runBlock_eq_ok_iff.mp h
  have hc := BlockChain.runBlockAt_eq_ok_iff.mp hs
  obtain ⟨hv, hb, hr⟩ := BlockChain.runBlockWith_eq_ok hc
  refine ⟨fork, hf, hv, hb, hr, ?_⟩
  unfold BlockChain.runBlockWith at hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  cases hc
  rfl

/-! ## The fold -/

@[simp] theorem runBlocks_nil (cfg : ChainConfig) (start : BlockChain) :
    runBlocks cfg start [] = .ok start := rfl

theorem runBlocks_cons (cfg : ChainConfig) (start : BlockChain) (block : Block)
    (blocks : List Block) :
    runBlocks cfg start (block :: blocks) =
      runBlock cfg start block >>= fun next => runBlocks cfg next blocks := rfl

theorem runBlocks_append (cfg : ChainConfig) (start : BlockChain) (blocks rest : List Block) :
    runBlocks cfg start (blocks ++ rest) =
      runBlocks cfg start blocks >>= fun mid => runBlocks cfg mid rest :=
  List.foldlM_append

theorem runBlocks_concat (cfg : ChainConfig) (start : BlockChain) (blocks : List Block)
    (block : Block) :
    runBlocks cfg start (blocks ++ [block]) =
      runBlocks cfg start blocks >>= fun mid => runBlock cfg mid block := by
  rw [runBlocks_append]
  cases runBlocks cfg start blocks with
  | error e => rfl
  | ok mid =>
    show runBlocks cfg mid [block] = runBlock cfg mid block
    rw [runBlocks_cons]
    cases runBlock cfg mid block <;> rfl

theorem runBlocks_concat_eq_ok_iff {cfg : ChainConfig} {start post : BlockChain}
    {blocks : List Block} {block : Block} :
    runBlocks cfg start (blocks ++ [block]) = .ok post ↔
      ∃ mid, runBlocks cfg start blocks = .ok mid ∧ runBlock cfg mid block = .ok post := by
  rw [runBlocks_concat]
  cases runBlocks cfg start blocks with
  | error e => simp [bind, Except.bind]
  | ok mid => simp [bind, Except.bind]

/-- A successful fold keeps the start's chain identity. -/
theorem runBlocks_chainId {cfg : ChainConfig} {start post : BlockChain} {blocks : List Block}
    (h : runBlocks cfg start blocks = .ok post) : post.chainId = start.chainId := by
  induction blocks generalizing start with
  | nil => cases h; rfl
  | cons block blocks ih =>
    rw [runBlocks_cons] at h
    obtain ⟨next, hn, h⟩ := Except.bind_eq_ok h
    obtain ⟨_, _, _, _, _, hid⟩ := runBlock_eq_ok hn
    exact (ih h).trans hid

end BlockChain

/-! ## Timestamps -/

/-- Header validation rejects a header whose timestamp does not exceed its
parent's: the parent is the chain's tip. A separate theorem from
`validateHeader_links`, whose two-component conclusion its callers destructure. -/
theorem validateHeader_timestamp_lt {rules : ForkRules} {chain : BlockChain}
    {header : Header} {tip : Block} (htip : chain.window.getLast? = some tip)
    (h : validateHeader rules chain header = .ok ()) :
    tip.header.timestamp < header.timestamp := by
  have hph := (validateHeader_links htip h).1
  unfold validateHeader at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨parent, hpar, h⟩ := Except.bind_eq_ok h
  rw [htip] at hpar
  simp only [Option.toExcept, Except.ok.injEq] at hpar
  subst hpar
  dsimp only at h
  rw [ite_eq_right (by simpa [Header.hash] using hph)] at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨bf, hbf, h⟩ := Except.bind_eq_ok h
  by_cases h1 : (header.excessBlobGas.any
      (· != calcExcessBlobGas rules.blob tip.header)) = true
  · rw [ite_eq_left h1] at h
    obtain ⟨_, hb, _⟩ := Except.bind_eq_ok h
    exact absurd hb (by simp)
  rw [ite_eq_right h1] at h
  by_cases h2 : header.gasUsed > header.gasLimit
  · rw [ite_eq_left h2] at h
    obtain ⟨_, hb, _⟩ := Except.bind_eq_ok h
    exact absurd hb (by simp)
  rw [ite_eq_right h2] at h
  by_cases h3 : bf ≠ header.baseFeePerGas
  · rw [ite_eq_left h3] at h
    obtain ⟨_, hb, _⟩ := Except.bind_eq_ok h
    exact absurd hb (by simp)
  rw [ite_eq_right h3] at h
  by_cases h4 : header.timestamp ≤ tip.header.timestamp
  · rw [ite_eq_left h4] at h
    obtain ⟨_, hb, _⟩ := Except.bind_eq_ok h
    exact absurd hb (by simp)
  · exact Nat.lt_of_not_le h4

/-- A successful block run's block is strictly later than the parent's tip. -/
theorem BlockChain.runBlock_timestamp_lt {cfg : ChainConfig} {parent post : BlockChain}
    {block tip : Block} (htip : parent.window.getLast? = some tip)
    (h : BlockChain.runBlock cfg parent block = .ok post) :
    tip.header.timestamp < block.header.timestamp := by
  obtain ⟨_, _, hv, _⟩ := BlockChain.runBlock_eq_ok h
  exact validateHeader_timestamp_lt htip hv

/-- Configured successful transition preserves canonicality. -/
theorem stateTransitionUsing_canonical {cfg : ChainConfig} {ch : BlockChain}
    (h : ch.Canonical) {block : Block} {ch'}
    (hp : BlockChain.runBlock cfg ch block = .ok ch') : ch'.Canonical := by
  obtain ⟨_, f, _, hs⟩ := BlockChain.runBlock_eq_ok_iff.mp hp
  exact BlockChain.runBlockWith_canonical h (BlockChain.runBlockAt_eq_ok_iff.mp hs)

theorem stateTransitionUsing_shapeCoherent {cfg : ChainConfig} {ch ch' : BlockChain}
    {block : Block} (h : BlockChain.runBlock cfg ch block = .ok ch') :
    cfg.ShapeCoherent ch' := by
  obtain ⟨_, f, hf, hrun⟩ := BlockChain.runBlock_eq_ok_iff.mp h
  intro b hb
  have hc := BlockChain.runBlockAt_eq_ok_iff.mp hrun
  have hblocks := (BlockChain.runBlockWith_eq_ok hc).2.1
  rw [hblocks, advanceWindow_getLast?] at hb
  cases hb
  refine ⟨f, hf, ?_⟩
  have hv := BlockChain.runBlockWith_header hc
  unfold validateHeader at hv
  obtain ⟨u, hshape, _⟩ := Except.bind_eq_ok hv
  cases u
  exact hshape

/-- The configured fork is no earlier than the parent's scheduled fork. -/
theorem stateTransitionUsing_fork_mono {cfg : ChainConfig} {ch ch' : BlockChain}
    {block parent : Block} {f₀ : Fork}
    (hlast : ch.window.getLast? = some parent)
    (h₀ : cfg.forkAt parent.header.number parent.header.timestamp = .ok f₀)
    (h : BlockChain.runBlock cfg ch block = .ok ch') :
    ∃ f, cfg.forkAt block.header.number block.header.timestamp = .ok f ∧
      f₀.index ≤ f.index ∧
      BlockChain.runBlockAt cfg f ch block = .ok (.ok ch') := by
  obtain ⟨_, f, hf, hrun⟩ := BlockChain.runBlock_eq_ok_iff.mp h
  obtain ⟨tip, htip, hnum, htime⟩ := validateHeader_succ
    (BlockChain.runBlockWith_header (BlockChain.runBlockAt_eq_ok_iff.mp hrun))
  rw [hlast] at htip
  cases htip
  exact ⟨f, hf, ChainConfig.forkAt_index_mono (by omega) (by omega) h₀ hf, hrun⟩

/-- On a selected proof-of-stake fork, the original static-success conclusion
is valid for any schedule; no uniformity premise is added to the frozen theorem. -/
theorem stateTransitionUsing_fork_mono_static_of_pow_none
    {cfg : ChainConfig} {ch ch' : BlockChain} {block parent : Block} {f₀ : Fork}
    (hlast : ch.window.getLast? = some parent)
    (h₀ : cfg.forkAt parent.header.number parent.header.timestamp = .ok f₀)
    (h : BlockChain.runBlock cfg ch block = .ok ch') :
    ∃ f, cfg.forkAt block.header.number block.header.timestamp = .ok f ∧
      f₀.index ≤ f.index ∧
      (f.ruleSet.proofOfWork = none →
        BlockChain.runBlockAt (ChainConfig.single ch.chainId f) f ch block = .ok (.ok ch')) := by
  obtain ⟨f, hf, hm, hs⟩ := stateTransitionUsing_fork_mono hlast h₀ h
  refine ⟨f, hf, hm, ?_⟩
  intro hp
  rw [BlockChain.runBlockAt_of_pow_none cfg f ch block hp] at hs
  rw [BlockChain.runBlockAt_single]
  exact hs

end Jaune
