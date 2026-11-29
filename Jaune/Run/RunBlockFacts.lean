import Jaune.Run.RunBlock
import Jaune.FrameRun.Facts

/-!
# The block function's renderer and its bridges

`RunError.render` is the text renderer of `BlockChain.RunError`, byte-identical
with the `String` errors of `stateTransitionUsing`, and
`stateTransitionUsing_eq_runBlock` is the bridge: today's rendered configured
transition is the block function with its error rendered. `keptStep_iff_runBlock`
relates the block function to `KeptStep`, which W3 replaces.
-/

namespace Jaune

namespace BlockChain

/-- The text of a block-function failure: delegation to the renderer of its
cause. A chain-identity mismatch renders as `ChainContextError.render`, since
`RulesLookupError.render (.context e) = e.render`. -/
def RunError.render : RunError → String
  | .rules e => e.render
  | .block e => e.render

end BlockChain

open BlockChain in
/-- The bridge (X3): the rendered configured transition is the block function
with its typed error rendered, on every input. -/
theorem stateTransitionUsing_eq_runBlock (cfg : ChainConfig) (parent : BlockChain)
    (block : Block) :
    stateTransitionUsing cfg parent block = (runBlock cfg parent block).mapError RunError.render := by
  unfold stateTransitionUsing runBlock
  cases cfg.checkChainId parent with
  | error e => rfl
  | ok u =>
    cases u
    cases cfg.forkAt block.header.number block.header.timestamp with
    | error e => rfl
    | ok fork =>
      simp only [Except.mapError, bind, Except.bind]
      cases stateTransitionScheduledTyped cfg fork parent block with
      | error e => rfl
      | ok r => cases r <;> rfl

open BlockChain in
/-- `KeptStep` is the block function's success with the fork the schedule
selects. -/
theorem keptStep_iff_runBlock {cfg : ChainConfig} {fork : Fork} {parent post : BlockChain}
    {block : Block} :
    KeptStep cfg fork parent block post ↔
      cfg.forkAt block.header.number block.header.timestamp = .ok fork ∧
        runBlock cfg parent block = .ok post := by
  constructor
  · intro h
    exact ⟨h.forkAt, runBlock_eq_ok_iff.mpr
      ⟨h.chainId, fork, h.forkAt, stateTransitionScheduledTyped_eq_ok_iff.mpr h.accepted⟩⟩
  · rintro ⟨hf, hr⟩
    obtain ⟨hc, fork', hf', hs⟩ := runBlock_eq_ok_iff.mp hr
    have e : fork' = fork := by
      have := hf'.symm.trans hf
      cases this
      rfl
    subst e
    exact ⟨hc, hf, stateTransitionScheduledTyped_eq_ok_iff.mp hs⟩

/-- A kept step's block is strictly later than its parent's tip. -/
theorem KeptStep.timestamp_lt {cfg : ChainConfig} {fork : Fork} {parent post : BlockChain}
    {block tip : Block} (h : KeptStep cfg fork parent block post)
    (htip : parent.window.getLast? = some tip) :
    tip.header.timestamp < block.header.timestamp :=
  BlockChain.runBlock_timestamp_lt htip (keptStep_iff_runBlock.mp h).2

end Jaune
