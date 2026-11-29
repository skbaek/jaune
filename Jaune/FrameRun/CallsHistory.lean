import Jaune.FrameRun.Calls
import Jaune.FrameRun.Facts

/-!
# Calls lifted to messages, transactions, bodies, blocks and kept histories (G2b, U102)

Wherever `Facts` lifts kept frames (`Root.frames` up to `KeptHistory.frames`), the calls
are lifted the same way: `calls` collects every call of every entered root, and `keptCalls`
applies the root's own settlement exactly as `Root.frames` does.

No top-level frame appears in any of these `calls` or `keptCalls` lists, whether it entered code
or finished at entry: a top-level frame was sent by no running frame, so it is not a call. The
lists hold only the inner calls a running root spawns, at every depth. A top-level frame that
finished at entry has no root and no run, so it spawns none. A statement about every frame of a
history, top-level frames included, quantifies over the roots (`BlockRun.roots`) or the frames
(`KeptHistory.frames`) as well.
-/

namespace Jaune

/-- Every call of the root's run: the inner calls it spawns, at every depth. The root's own
top-level frame is not among them. -/
def Root.calls (root : Root) : List Frame.Run.Call := root.run.calls

/-- The root's kept calls, empty when the root's own settlement does not commit, as `Root.frames`. -/
def Root.keptCalls (root : Root) : List Frame.Run.Call :=
  if Frame.settlementCommits root.frame root.outcome then root.run.keptCalls else []

theorem Root.keptCalls_of_failed {root : Root}
    (failed : Frame.settlementCommits root.frame root.outcome = false) : root.keptCalls = [] := by
  simp [Root.keptCalls, failed]

theorem Root.keptCalls_of_success {root : Root}
    (success : Frame.settlementCommits root.frame root.outcome = true) :
    root.keptCalls = root.run.keptCalls := by
  simp [Root.keptCalls, success]

theorem Root.keptCalls_sublist (root : Root) : root.keptCalls.Sublist root.calls := by
  unfold Root.keptCalls Root.calls
  split
  · exact Frame.Run.keptCalls_sublist _
  · exact List.nil_sublist _

def TopLevel.Result.calls (run : TopLevel.Result) : List Frame.Run.Call :=
  run.enteredRoot.toList.flatMap Root.calls

def TopLevel.Result.keptCalls (run : TopLevel.Result) : List Frame.Run.Call :=
  run.enteredRoot.toList.flatMap Root.keptCalls

def Transaction.Result.calls (transaction : Transaction.Result) : List Frame.Run.Call :=
  transaction.message.calls

def Transaction.Result.keptCalls (transaction : Transaction.Result) : List Frame.Run.Call :=
  transaction.message.keptCalls

def Block.BodyRecord.calls (run : Block.BodyRecord) : List Frame.Run.Call := run.roots.flatMap Root.calls

def Block.BodyRecord.keptCalls (run : Block.BodyRecord) : List Frame.Run.Call := run.roots.flatMap Root.keptCalls

def BodyPhase.calls (phase : BodyPhase) : List Frame.Run.Call := phase.roots.flatMap Root.calls

def BodyPhase.keptCalls (phase : BodyPhase) : List Frame.Run.Call :=
  phase.roots.flatMap Root.keptCalls

def BodyRun.calls (run : BodyRun) : List Frame.Run.Call := run.roots.flatMap Root.calls

def BodyRun.keptCalls (run : BodyRun) : List Frame.Run.Call := run.roots.flatMap Root.keptCalls

/-- A block's recorded phases make exactly its calls and kept calls. -/
theorem Block.BodyRecord.exists_bodyRoots_calls {fork parent block run}
    (executed : Block.runBodyRecorded fork parent block = .ok run) :
    ∃ body, BodyRoots run.context run.parent.state block.transactions block.ommers block.withdrawals
      run.final body ∧
      body.roots = run.roots ∧ body.calls = run.calls ∧ body.keptCalls = run.keptCalls := by
  obtain ⟨body, roots, rootsEq, _⟩ := Block.BodyRecord.exists_bodyRoots executed
  exact ⟨body, roots, rootsEq, by simp [BodyRun.calls, Block.BodyRecord.calls, rootsEq],
    by simp [BodyRun.keptCalls, Block.BodyRecord.keptCalls, rootsEq]⟩

def KeptBlock.calls (block : KeptBlock) : List Frame.Run.Call := block.run.calls

def KeptBlock.keptCalls (block : KeptBlock) : List Frame.Run.Call := block.run.keptCalls

/-- Every call of every top-level root of the history. No top-level frame is a call. -/
def IsHistory.calls (blocks : List KeptBlock) : List Frame.Run.Call := blocks.flatMap KeptBlock.calls

/-- The kept calls of every top-level root of the history, after each root's own settlement.
No top-level frame is a call, and a kept call's own child may still have reverted. -/
def IsHistory.keptCalls (blocks : List KeptBlock) : List Frame.Run.Call :=
  blocks.flatMap KeptBlock.keptCalls

theorem IsHistory.calls_append (blocks : List KeptBlock) (last : KeptBlock) :
    IsHistory.calls (blocks ++ [last]) = IsHistory.calls blocks ++ last.calls := by
  simp [IsHistory.calls]

theorem IsHistory.keptCalls_append (blocks : List KeptBlock) (last : KeptBlock) :
    IsHistory.keptCalls (blocks ++ [last]) = IsHistory.keptCalls blocks ++ last.keptCalls := by
  simp [IsHistory.keptCalls]

/-- Every call of a kept history is a call of one of the history's entered roots. -/
theorem IsHistory.mem_calls {blocks : List KeptBlock} {c : Frame.Run.Call} :
    c ∈ IsHistory.calls blocks ↔ ∃ block ∈ blocks, ∃ root ∈ block.run.roots, c ∈ root.run.calls := by
  simp [IsHistory.calls, KeptBlock.calls, Block.BodyRecord.calls, Root.calls]

end Jaune
