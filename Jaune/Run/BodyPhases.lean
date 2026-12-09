import Jaune.FrameRun.CallsHistory

/-!
# The five body phases

`Block.BodyRecord.phases` reads the recorded body as pre-execution calls,
transactions, withdrawals, requests, and final operations. Each phase starts at
the preceding phase's final interim result. For a recorded block body every replay
succeeds, and the phase view preserves the order of its executions and calls.
-/

namespace Jaune

open Jaune

/-- One phase replayed: the operations `ops` run from `start`. -/
private def phaseFrom (block : BlockContext) (start : Jaune.Body.InterimResult) (ops : List BodyOperation) :
    Body.RecordedResult :=
  match Body.runRecorded block start ops with
  | .ok recorded => recorded
  | .error _ => ⟨[], start⟩

private theorem phaseFrom_of_ran {block : BlockContext} {start : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {recorded : Body.RecordedResult}
    (h : Body.runRecorded block start ops = .ok recorded) :
    phaseFrom block start ops = recorded := by
  unfold phaseFrom
  rw [h]

/-- The five phases of a block body's result, each read from the previous phase's final
interim result, starting from the parent's state. -/
def Block.BodyRecord.phases (r : Block.BodyRecord) : Block.BodyRecord.Phases :=
  let pre := phaseFrom r.context (.init r.parent.state) (Body.preExecutionOperations r.context)
  let transactions := phaseFrom r.context pre.final (Jaune.Body.transactionOperations r.transactions)
  let withdrawals := phaseFrom r.context transactions.final
    (Body.withdrawalOperations r.context (r.transactions.length + 1) r.block.withdrawals)
  let requests := phaseFrom r.context withdrawals.final
    (Body.requestOperations r.context (r.transactions.length + 1))
  let finish := phaseFrom r.context requests.final (Body.finalOperations r.context r.block.ommers)
  ⟨r.transactions, pre, transactions, withdrawals, requests, finish⟩

/-- Reading the five phases preserves the complete list of recorded operations. -/
theorem Block.BodyRecord.phases_records {fork : Fork} {parent : BlockChain} {block : Block}
    {r : Block.BodyRecord} (ran : Block.runBodyRecorded fork parent block = .ok r) :
    r.phases.records = r.operationResults := by
  unfold Block.runBodyRecorded at ran
  obtain ⟨decoded, _, ran⟩ := Except.bind_eq_ok ran
  obtain ⟨whole, recorded, ran⟩ := Except.bind_eq_ok ran
  cases ran
  rw [Body.operations, Body.postExecutionOperations, List.append_assoc] at recorded
  obtain ⟨pre, afterPre, hp, afterPreRun, recordsEq, _⟩ := Body.runRecorded_split recorded
  obtain ⟨txs, afterTxs, ht, afterTxsRun, txRecords, _⟩ := Body.runRecorded_split afterPreRun
  obtain ⟨wds, afterWds, hw, afterWdsRun, wdRecords, _⟩ := Body.runRecorded_split afterTxsRun
  obtain ⟨requests, finish, hq, hf, requestRecords, _⟩ := Body.runRecorded_split afterWdsRun
  simp only [Block.BodyRecord.phases, Block.BodyRecord.context]
  rw [phaseFrom_of_ran hp, phaseFrom_of_ran ht, phaseFrom_of_ran hw, phaseFrom_of_ran hq, phaseFrom_of_ran hf]
  simp only [Block.BodyRecord.Phases.records, recordsEq, txRecords, wdRecords, requestRecords, List.append_assoc]

/-- The phase view preserves the entered executions of the recorded body. -/
theorem Block.BodyRecord.phases_roots {fork : Fork} {parent : BlockChain} {block : Block}
    {r : Block.BodyRecord} (ran : Block.runBodyRecorded fork parent block = .ok r) :
    r.phases.executions = r.executions := by
  simp only [Block.BodyRecord.Phases.executions, Block.BodyRecord.executions, Block.BodyRecord.phases_records ran]

/-- The phase view preserves calls and kept calls of the recorded body. -/
theorem Block.BodyRecord.phases_calls {fork : Fork} {parent : BlockChain} {block : Block}
    {r : Block.BodyRecord} (ran : Block.runBodyRecorded fork parent block = .ok r) :
    r.phases.calls = r.calls ∧ r.phases.keptCalls = r.keptCalls := by
  simp only [Block.BodyRecord.Phases.calls, Block.BodyRecord.Phases.keptCalls, Block.BodyRecord.calls, Block.BodyRecord.keptCalls,
    Block.BodyRecord.phases_roots ran, and_self]

end Jaune
