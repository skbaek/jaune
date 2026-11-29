import Jaune.Run.RunBlockChecked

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

/-- The former scheduled entry point and the common adapter have equal results. -/
theorem runCanonical_eq_scheduled (cfg : ChainConfig) (fork : Fork)
    (parent : CheckedBlockChain) (candidate : CanonicalBlock) :
    runCanonical cfg fork parent candidate = addBlockToChainScheduledChecked cfg fork parent candidate := rfl

/-- With the caller's chain and fork checks, envelope acceptance is exactly the
size check and successful configured block run. -/
theorem runCanonical_accepts_iff {cfg : ChainConfig} {fork : Fork}
    {parent : CheckedBlockChain} {candidate : CanonicalBlock} {post : BlockChain}
    (chain : cfg.checkChainId parent.val = .ok ())
    (selected : cfg.forkAt candidate.block.header.number candidate.block.header.timestamp = .ok fork) :
    runCanonical cfg fork parent candidate = .ok (.inl post) ↔
      checkBlockRlpSize fork.ruleSet.block candidate.rawSize = .ok () ∧
        runBlock cfg parent.val candidate.block = .ok post := by
  rw [runCanonical_eq_scheduled]
  exact addBlockToChainScheduledChecked_accepts_iff chain selected

end BlockChain

/-- Package the block and post-state of an accepted envelope with its evidence. -/
def CheckedBlockChain.ofRunCanonical {cfg : ChainConfig} {fork : Fork}
    {parent : CheckedBlockChain} {candidate : CanonicalBlock} {post : BlockChain}
    (accepted : BlockChain.runCanonical cfg fork parent candidate = .ok (.inl post)) :
    CheckedBlockChain :=
  CheckedBlockChain.ofScheduledImport (cfg := cfg) (f := fork) (cc := parent)
    (cb := candidate) (ch' := post) (by
      rw [← BlockChain.runCanonical_eq_scheduled]
      exact accepted)

theorem CheckedBlockChain.ofRunCanonical_val {cfg : ChainConfig} {fork : Fork}
    {parent : CheckedBlockChain} {candidate : CanonicalBlock} {post : BlockChain}
    (accepted : BlockChain.runCanonical cfg fork parent candidate = .ok (.inl post)) :
    (CheckedBlockChain.ofRunCanonical accepted).val = post := rfl

theorem CheckedBlockChain.ofRunCanonical_tip {cfg : ChainConfig} {fork : Fork}
    {parent : CheckedBlockChain} {candidate : CanonicalBlock} {post : BlockChain}
    (accepted : BlockChain.runCanonical cfg fork parent candidate = .ok (.inl post)) :
    (CheckedBlockChain.ofRunCanonical accepted).tip = candidate.block := rfl

theorem CheckedBlockChain.ofRunCanonical_single {chainId : UInt64} {fork : Fork}
    {parent : CheckedBlockChain} {candidate : CanonicalBlock} {post : BlockChain}
    (accepted : BlockChain.runCanonical (ChainConfig.single chainId fork) fork parent candidate =
      .ok (.inl post)) :
    CheckedBlockChain.ofRunCanonical accepted =
      CheckedBlockChain.ofImport (f := fork) (cc := parent) (cb := candidate) (ch' := post)
        (by rwa [← BlockChain.runCanonical_single chainId]) := rfl

end Jaune
