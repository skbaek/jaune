import Jaune.Run.RunBlock

/-! # Canonical block envelopes after fork selection -/

namespace Jaune

namespace BlockChain

/-- The chain run checks its identity, selects its fork and then uses the
already-selected adapter. -/
theorem runBlock_eq_runBlockAt (cfg : ChainConfig) (parent : BlockChain) (block : Block) :
    runBlock cfg parent block = (do
      Except.mapError (RunError.rules ∘ RulesLookupError.context) (cfg.checkChainId parent)
      let fork ← Except.mapError RunError.rules
        (cfg.forkAt block.header.number block.header.timestamp)
      match runBlockAt cfg fork parent block with
      | .error error => .error (.rules error)
      | .ok result => result.mapError RunError.block) := rfl

/-- With the caller's chain and fork checks, envelope acceptance is exactly the
size check and successful configured block run. -/
theorem runCanonical_accepts_iff {cfg : ChainConfig} {fork : Fork}
    {parent : BlockChain} {candidate : CanonicalBlock} {post : BlockChain}
    (chain : cfg.checkChainId parent = .ok ())
    (selected : cfg.forkAt candidate.block.header.number candidate.block.header.timestamp = .ok fork) :
    runCanonical cfg fork parent candidate = .ok (.inl post) ↔
      checkBlockRlpSize fork.ruleSet.block candidate.rawSize = .ok () ∧
        runBlock cfg parent candidate.block = .ok post := by
  rw [runCanonical_ok_iff, runBlock_eq_ok_iff]
  constructor
  · rintro ⟨size, run⟩
    exact ⟨size, chain, fork, selected, run⟩
  · rintro ⟨size, _, fork', selected', run⟩
    rw [selected] at selected'
    cases selected'
    exact ⟨size, run⟩

/-- Envelope acceptance for the static lane, whose configuration uses the
parent's chain identity and the fixture's selected fork. -/
theorem runCanonical_single_accepts_iff {fork : Fork} {parent : BlockChain}
    {candidate : CanonicalBlock} {post : BlockChain} :
    runCanonical (ChainConfig.single parent.chainId fork) fork parent candidate = .ok (.inl post) ↔
      checkBlockRlpSize fork.ruleSet.block candidate.rawSize = .ok () ∧
        runBlock (ChainConfig.single parent.chainId fork) parent candidate.block = .ok post :=
  runCanonical_accepts_iff (by simp [ChainConfig.checkChainId, ChainConfig.single])
    (ChainConfig.single_forkAt _ _ _ _)

end BlockChain

/-- Package the block and post-state of an accepted envelope with its evidence. -/
def CheckedBlockChain.ofRunCanonical {cfg : ChainConfig} {fork : Fork}
    {parent : CheckedBlockChain} {candidate : CanonicalBlock} {post : BlockChain}
    (accepted : BlockChain.runCanonical cfg fork parent.val candidate = .ok (.inl post)) :
    CheckedBlockChain :=
  let valid := BlockChain.validContext_of_scheduled (cc := parent) (BlockChain.runCanonical_ok_iff.mp accepted).2
  CheckedBlockChain.ofEvidence post candidate.block valid.1 valid.2.1 valid.2.2.1 valid.2.2.2

theorem CheckedBlockChain.ofRunCanonical_val {cfg : ChainConfig} {fork : Fork}
    {parent : CheckedBlockChain} {candidate : CanonicalBlock} {post : BlockChain}
    (accepted : BlockChain.runCanonical cfg fork parent.val candidate = .ok (.inl post)) :
    (CheckedBlockChain.ofRunCanonical (parent := parent) accepted).val = post := rfl

theorem CheckedBlockChain.ofRunCanonical_tip {cfg : ChainConfig} {fork : Fork}
    {parent : CheckedBlockChain} {candidate : CanonicalBlock} {post : BlockChain}
    (accepted : BlockChain.runCanonical cfg fork parent.val candidate = .ok (.inl post)) :
    (CheckedBlockChain.ofRunCanonical (parent := parent) accepted).tip = candidate.block := rfl

end Jaune
