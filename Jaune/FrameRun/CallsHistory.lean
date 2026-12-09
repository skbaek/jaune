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
  transaction.messageResult.calls

def Transaction.Result.keptCalls (transaction : Transaction.Result) : List Frame.Run.Call :=
  transaction.messageResult.keptCalls

def Block.BodyRecord.calls (run : Block.BodyRecord) : List Frame.Run.Call := run.roots.flatMap Root.calls

def Block.BodyRecord.keptCalls (run : Block.BodyRecord) : List Frame.Run.Call := run.roots.flatMap Root.keptCalls

def Body.RecordedResult.calls (recorded : Body.RecordedResult) : List Frame.Run.Call :=
  recorded.roots.flatMap Root.calls

def Body.RecordedResult.keptCalls (recorded : Body.RecordedResult) : List Frame.Run.Call :=
  recorded.roots.flatMap Root.keptCalls

def Block.BodyRecord.Phases.calls (run : Block.BodyRecord.Phases) : List Frame.Run.Call := run.roots.flatMap Root.calls

def Block.BodyRecord.Phases.keptCalls (run : Block.BodyRecord.Phases) : List Frame.Run.Call := run.roots.flatMap Root.keptCalls

end Jaune
