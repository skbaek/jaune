import Jaune.Run.BlockRecord
import Jaune.Run.RunBlockFacts
import Jaune.FrameRun.EnteredExecutions

/-!
# The record of a block the chain ran: equivalence, determinacy, bridges

A record with a given parent, block and post-state exists exactly when
`runBlock` returns that post-state. The parent and block determine the
record, and its frames run from their recorded entry states.
-/

namespace Jaune

namespace Block.Run

variable {cfg : ChainConfig}

/-! ## Reading the record -/

theorem forkAt_eq (r : Block.Run cfg) :
    cfg.forkAt r.block.header.number r.block.header.timestamp = .ok r.fork :=
  BlockChain.forkAt_selectedFork r.ran

theorem run_eq (r : Block.Run cfg) : Block.runBodyRecorded r.fork r.parent r.block = .ok r.body :=
  r.body_eq

/-- The body run records the record's fork, parent and block. -/
theorem body_eq_fields (r : Block.Run cfg) :
    r.body.fork = r.fork ∧ r.body.parent = r.parent ∧ r.body.block = r.block :=
  Block.runBodyRecorded_eq r.run_eq

/-- The body run's final interim result carries the post-state. -/
theorem post_state (r : Block.Run cfg) : r.body.final.state = r.post.state := by
  obtain ⟨_, fork, hf, hs⟩ := BlockChain.runBlock_eq_ok_iff.mp r.ran
  obtain ⟨run, hrun, hfinal⟩ := Block.exists_runBodyRecorded (BlockChain.runBlockAt_eq_ok_iff.mp hs)
  have hb := r.body_eq
  rw [BlockChain.selectedFork_eq r.ran hf] at hb
  rw [Except.ok.inj (hb.symm.trans hrun)]
  exact hfinal

theorem gasLimit_lt (r : Block.Run cfg) : r.block.header.gasLimit < 2 ^ 63 := by
  obtain ⟨_, _, header, _⟩ := BlockChain.runBlock_eq_ok r.ran
  exact validateHeader_gasLimit_lt header

/-- The record's block is strictly later than its parent's tip. -/
theorem timestamp_lt (r : Block.Run cfg) {tip : Block} (htip : r.parent.window.getLast? = some tip) :
    tip.header.timestamp < r.block.header.timestamp :=
  BlockChain.runBlock_timestamp_lt htip r.ran

/-! ## A3 at the block level -/

/-- A successful block run has a body run under the fork the schedule selected. -/
theorem exists_body {parent post : BlockChain} {block : Block}
    (h : BlockChain.runBlock cfg parent block = .ok post) :
    ∃ body, Block.runBodyRecorded (BlockChain.selectedFork h) parent block = .ok body := by
  obtain ⟨_, fork, hf, hs⟩ := BlockChain.runBlock_eq_ok_iff.mp h
  obtain ⟨run, hrun, _⟩ := Block.exists_runBodyRecorded (BlockChain.runBlockAt_eq_ok_iff.mp hs)
  exact ⟨run, by rw [BlockChain.selectedFork_eq h hf]; exact hrun⟩

/-- Recover the body record of an accepted block by running the recording function. -/
def ofRunBlock {parent post : BlockChain} {block : Block}
    (accepted : BlockChain.runBlock cfg parent block = .ok post) :
    {r : Block.Run cfg // r.parent = parent ∧ r.block = block ∧ r.post = post} :=
  match recorded : Block.runBodyRecorded (BlockChain.selectedFork accepted) parent block with
  | .ok body => ⟨⟨parent, block, post, body, accepted, recorded⟩, rfl, rfl, rfl⟩
  | .error _ => False.elim (by
    obtain ⟨body, ok⟩ := exists_body accepted
    rw [recorded] at ok
    cases ok)

/-- Every accepted block has a corresponding recorded run. -/
theorem of_runBlock {parent post : BlockChain} {block : Block}
    (accepted : BlockChain.runBlock cfg parent block = .ok post) :
    ∃ r : Block.Run cfg, r.parent = parent ∧ r.block = block ∧ r.post = post :=
  ⟨(ofRunBlock accepted).val, (ofRunBlock accepted).property⟩

/-- A3, block level, both directions: a record of a block the chain ran from `parent`
to `post` exists exactly when the block function returns `post`. -/
theorem iff {parent post : BlockChain} {block : Block} :
    (∃ r : Block.Run cfg, r.parent = parent ∧ r.block = block ∧ r.post = post) ↔
      BlockChain.runBlock cfg parent block = .ok post := by
  constructor
  · rintro ⟨r, rfl, rfl, rfl⟩
    exact r.ran
  · exact of_runBlock

/-- A3 determinacy, block level: a record is determined by its parent and block. -/
theorem unique {r r' : Block.Run cfg} (hp : r.parent = r'.parent) (hb : r.block = r'.block) :
    r = r' := by
  obtain ⟨p, b, post, body, ran, be⟩ := r
  obtain ⟨p', b', post', body', ran', be'⟩ := r'
  dsimp only at hp hb
  subst hp hb
  cases Except.ok.inj (ran.symm.trans ran')
  cases Except.ok.inj (be.symm.trans be')
  rfl

/-! ## A4 for one block -/

/-- Every top-level frame a record's body enters is a run of `Frame.run` from its recorded
entry state, and that state is entered; the record is the only premise. -/
theorem executions_run_entered (r : Block.Run cfg) :
    ∀ execution ∈ r.body.executions, Frame.run execution.running = execution.outcome ∧ execution.running.Entered :=
  fun execution hr => ⟨(Frame.run_iff _ _).mp ⟨execution.run⟩,
    Block.BodyRecord.executions_entered r.run_eq r.gasLimit_lt execution hr⟩

/-- Every frame inside a top-level frame of a record's body is a run of `Frame.run` from its
recorded entry state, and that state is entered. -/
theorem frames_run_entered (r : Block.Run cfg) {execution : TopLevel.Execution} (hr : execution ∈ r.body.executions) :
    ∀ n ∈ execution.run.frames, Frame.run n.start = n.exit ∧ n.start.Entered :=
  fun n hn => ⟨(Frame.run_iff _ _).mp ⟨n.run⟩,
    Frame.Run.frames_entered execution.run (r.executions_run_entered execution hr).2 hn⟩

/-- Every kept frame of a record's body is a run of `Frame.run` from its recorded start. -/
theorem kept_run_eq (r : Block.Run cfg) : ∀ k ∈ r.body.frames, Frame.run k.node.start = k.node.exit :=
  fun k _ => (Frame.run_iff _ _).mp ⟨k.node.run⟩

end Block.Run

end Jaune
