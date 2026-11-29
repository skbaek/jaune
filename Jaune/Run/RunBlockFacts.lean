import Jaune.Run.RunBlock

/-!
# The block function's renderer and its bridges

`RunError.render` is the text renderer of `BlockChain.RunError`, byte-identical
with the `String` errors of `stateTransitionUsing`, and
`stateTransitionUsing_eq_runBlock` is the bridge: today's rendered configured
transition is the block function with its error rendered.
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

end Jaune
