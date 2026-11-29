import Jaune.Run.RunBlock

/-!
# The checked entry points the fixture runner calls, against `runBlock`

The fixture runner's block evaluator (`evaluateFixtureBlockObserved` in `Main.lean`) adds a
decoded block to its parent snapshot through one of two checked entry points:
`addBlockToChainScheduledChecked` on a transition label, after `fixtureImportFork` has checked
the schedule, the chain identity and the fork lookup; and `addBlockToChainChecked` on a static
label, which checks neither, under the label's one fork. The exact-TTD lane
(`Jaune.FixtureTransition`) calls the second under the fork its phase ledger selects.

Each theorem here says that the entry point accepts a block exactly when the block-size check
of EIP-7934 passes and `BlockChain.runBlock` succeeds with the same post-chain (goal
`jaune-adequacy-and-names-v1`, A2). The scheduled entry point takes as premises the two checks
its caller made; the static one is read under `ChainConfig.single` with the parent's own chain
identity, so `runBlock_single`'s chain-identity branch is the one taken.
-/

namespace Jaune

/-- The scheduled checked entry point, given the chain-identity check and the fork lookup its
caller has made, accepts a block exactly when the block-size check passes and `runBlock`
succeeds with the same post-chain. -/
theorem addBlockToChainScheduledChecked_accepts_iff {cfg : ChainConfig} {fork : Fork}
    {parent : CheckedBlockChain} {cb : CanonicalBlock} {post : BlockChain}
    (hchain : cfg.checkChainId parent.val = .ok ())
    (hfork : cfg.forkAt cb.block.header.number cb.block.header.timestamp = .ok fork) :
    addBlockToChainScheduledChecked cfg fork parent cb = .ok (.inl post) ↔
      checkBlockRlpSize fork.ruleSet.block cb.rawSize = .ok () ∧
        BlockChain.runBlock cfg parent.val cb.block = .ok post := by
  unfold addBlockToChainScheduledChecked
  rw [BlockChain.runCanonical_ok_iff, BlockChain.runBlock_eq_ok_iff]
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨hs, hchain, fork, hfork, ht⟩
  · rintro ⟨hs, _, fork', hfork', ht⟩
    rw [hfork] at hfork'
    cases hfork'
    exact ⟨hs, ht⟩

/-- The static checked entry point accepts a block exactly when the block-size check passes
and `runBlock` succeeds under the single-fork configuration with the parent's chain
identity. -/
theorem addBlockToChainChecked_accepts_iff {fork : Fork} {chainId : UInt64}
    {parent : CheckedBlockChain} {cb : CanonicalBlock} {post : BlockChain}
    (hchain : parent.val.chainId = chainId) :
    addBlockToChainChecked fork parent cb = .ok (.inl post) ↔
      checkBlockRlpSize fork.ruleSet.block cb.rawSize = .ok () ∧
        BlockChain.runBlock (ChainConfig.single chainId fork) parent.val cb.block = .ok post := by
  rw [← BlockChain.runCanonical_single chainId, BlockChain.runCanonical_ok_iff,
    BlockChain.runBlockAt_single, BlockChain.runBlock_single, ite_eq_left hchain.symm]
  cases stateTransitionTyped fork parent.val cb.block <;> simp [Except.mapError]

end Jaune
