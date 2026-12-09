import Jaune.FrameRun.Calls
import Jaune.FrameRun.Facts

/-!
# Calls lifted to messages, transactions, bodies, blocks and kept histories (G2b, U102)

Wherever `Facts` lifts kept frames (`TopLevel.Execution.frames` up to `KeptHistory.frames`), the calls
are lifted the same way: `calls` collects every call of every entered execution, and `keptCalls`
applies the execution's own settlement exactly as `TopLevel.Execution.frames` does.

No top-level frame appears in any of these `calls` or `keptCalls` lists, whether it entered code
or finished at entry: a top-level frame was sent by no running frame, so it is not a call. The
lists hold only the inner calls a running execution spawns, at every depth. A top-level frame that
finished at entry has no execution and no run, so it spawns none. A statement about every frame of a
history, top-level frames included, quantifies over the executions (`BlockRun.executions`) or the frames
(`KeptHistory.frames`) as well.
-/

namespace Jaune

/-- Every call of the execution's run: the inner calls it spawns, at every depth. The execution's own
top-level frame is not among them. -/
def TopLevel.Execution.calls (execution : TopLevel.Execution) : List Frame.Run.Call := execution.run.calls

/-- The execution's kept calls, empty when the execution's own settlement does not commit, as `TopLevel.Execution.frames`. -/
def TopLevel.Execution.keptCalls (execution : TopLevel.Execution) : List Frame.Run.Call :=
  if Frame.settlementCommits execution.frame execution.outcome then execution.run.keptCalls else []

theorem TopLevel.Execution.keptCalls_of_failed {execution : TopLevel.Execution}
    (failed : Frame.settlementCommits execution.frame execution.outcome = false) : execution.keptCalls = [] := by
  simp [TopLevel.Execution.keptCalls, failed]

theorem TopLevel.Execution.keptCalls_of_success {execution : TopLevel.Execution}
    (success : Frame.settlementCommits execution.frame execution.outcome = true) :
    execution.keptCalls = execution.run.keptCalls := by
  simp [TopLevel.Execution.keptCalls, success]

theorem TopLevel.Execution.keptCalls_sublist (execution : TopLevel.Execution) : execution.keptCalls.Sublist execution.calls := by
  unfold TopLevel.Execution.keptCalls TopLevel.Execution.calls
  split
  · exact Frame.Run.keptCalls_sublist _
  · exact List.nil_sublist _

def TopLevel.Result.calls (run : TopLevel.Result) : List Frame.Run.Call :=
  run.execution?.toList.flatMap TopLevel.Execution.calls

def TopLevel.Result.keptCalls (run : TopLevel.Result) : List Frame.Run.Call :=
  run.execution?.toList.flatMap TopLevel.Execution.keptCalls

def Transaction.Result.calls (transaction : Transaction.Result) : List Frame.Run.Call :=
  transaction.messageResult.calls

def Transaction.Result.keptCalls (transaction : Transaction.Result) : List Frame.Run.Call :=
  transaction.messageResult.keptCalls

def Block.BodyRecord.calls (run : Block.BodyRecord) : List Frame.Run.Call := run.executions.flatMap TopLevel.Execution.calls

def Block.BodyRecord.keptCalls (run : Block.BodyRecord) : List Frame.Run.Call := run.executions.flatMap TopLevel.Execution.keptCalls

def Body.RecordedResult.calls (recorded : Body.RecordedResult) : List Frame.Run.Call :=
  recorded.executions.flatMap TopLevel.Execution.calls

def Body.RecordedResult.keptCalls (recorded : Body.RecordedResult) : List Frame.Run.Call :=
  recorded.executions.flatMap TopLevel.Execution.keptCalls

def Block.BodyRecord.Phases.calls (run : Block.BodyRecord.Phases) : List Frame.Run.Call := run.executions.flatMap TopLevel.Execution.calls

def Block.BodyRecord.Phases.keptCalls (run : Block.BodyRecord.Phases) : List Frame.Run.Call := run.executions.flatMap TopLevel.Execution.keptCalls

end Jaune
