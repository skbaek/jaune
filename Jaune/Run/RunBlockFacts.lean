import Jaune.Run.RunBlock

/-! # Rendered diagnostics for the block function -/

namespace Jaune

namespace BlockChain

/-- The text of a block-function failure: delegation to the renderer of its
cause. A chain-identity mismatch renders as `ChainContextError.render`, since
`RulesLookupError.render (.context e) = e.render`. -/
def RunError.render : RunError → String
  | .rules e => e.render
  | .block e => e.render

end BlockChain

end Jaune
