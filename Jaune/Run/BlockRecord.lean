import Jaune.Run.RunBlock

/-!
# The record of a block the chain ran

`Block.Run cfg` is the one record of a block the chain ran under the configuration
`cfg` (goal `jaune-adequacy-and-names-v1`, H2): the parent, the block, the
post-state, the recording body run, and, as a field of the record itself, the
proof that the block function succeeded with that post-state. It sits beside
`KeptBlock` and `KeptStep`, which it replaces in a later unit; the bridges and the
block-level equivalence are in `Jaune.Run.BlockRecordFacts`.

The fork is not a field. `runBlock` selects it from the schedule, so a successful
run determines it: `BlockChain.selectedFork` reads it back from `ran`.
-/

namespace Jaune

namespace BlockChain

/-- A successful block run's schedule lookup succeeded. -/
theorem forkAt_of_runBlock {cfg : ChainConfig} {parent post : BlockChain} {block : Block}
    (h : runBlock cfg parent block = .ok post) :
    ∃ fork, cfg.forkAt block.header.number block.header.timestamp = .ok fork := by
  obtain ⟨_, fork, hf, _⟩ := runBlock_eq_ok_iff.mp h
  exact ⟨fork, hf⟩

/-- The fork the schedule selected for a block that ran. -/
def selectedFork {cfg : ChainConfig} {parent post : BlockChain} {block : Block}
    (h : runBlock cfg parent block = .ok post) : Fork :=
  match hf : cfg.forkAt block.header.number block.header.timestamp with
  | .ok fork => fork
  | .error _ => False.elim (by
      obtain ⟨_, hf'⟩ := forkAt_of_runBlock h
      rw [hf] at hf'
      cases hf')

theorem forkAt_selectedFork {cfg : ChainConfig} {parent post : BlockChain} {block : Block}
    (h : runBlock cfg parent block = .ok post) :
    cfg.forkAt block.header.number block.header.timestamp = .ok (selectedFork h) := by
  unfold selectedFork
  split
  · assumption
  · rename_i hf
    obtain ⟨_, hf'⟩ := forkAt_of_runBlock h
    rw [hf] at hf'
    cases hf'

/-- The selected fork is the one the schedule returns. -/
theorem selectedFork_eq {cfg : ChainConfig} {parent post : BlockChain} {block : Block}
    {fork : Fork} (h : runBlock cfg parent block = .ok post)
    (hf : cfg.forkAt block.header.number block.header.timestamp = .ok fork) :
    selectedFork h = fork := by
  have := (forkAt_selectedFork h).symm.trans hf
  cases this
  rfl

end BlockChain

/-- A block the chain ran under `cfg`: the block function succeeded on `parent` and
`block` with `post`, and `body` is the recording body run under the fork the
schedule selected. -/
structure Block.Run (cfg : ChainConfig) where
  parent : BlockChain
  block : Block
  post : BlockChain
  body : Block.BodyRecord
  ran : BlockChain.runBlock cfg parent block = .ok post
  body_eq : Block.runBodyRecorded (BlockChain.selectedFork ran) parent block = .ok body

/-- The fork the schedule selected for the run's block. -/
def Block.Run.fork {cfg : ChainConfig} (r : Block.Run cfg) : Fork :=
  BlockChain.selectedFork r.ran

end Jaune
