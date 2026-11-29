import Jaune.FrameRun.CallsHistory

/-!
# The five body phases as a view of the block body's result

`BlockRun.phases` reads a block body's result (`BlockRun`) as its five ordered phases
(`BodyRun`: pre-execution system calls, transactions, withdrawals, requests, and the final
rewards and access-list operations), goal `jaune-adequacy-and-names-v1`, H3. It is a function,
so a result has its phases by definition, and `BodyRoots` stops being a second record with an
existence theorem of its own: on a result of `BlockRun.run` the phases satisfy `BodyRoots`
(`BlockRun.phases_bodyRoots`), they are the only record that does (`BlockRun.bodyRoots_iff`),
and their records are the result's records in order (`BlockRun.phases_records`).

`BlockRun` keeps the records of its operations but not the prefix between two phases, so each
phase is read by replaying its operations from the previous phase's final prefix. On a result
of `BlockRun.run` every replay succeeds (the theorems below); the empty phase at the starting
prefix is what the function returns off that image, and no theorem reaches it.

The names are provisional, in today's vocabulary: the W2 map renames `BlockRun` to
`Block.BodyResult`, and W3 renames `BodyRun` to `Block.BodyResult.Phases`, which makes this
`Block.BodyResult.phases : Block.BodyResult → Block.BodyResult.Phases`.
-/

namespace Jaune

open Jaune

/-- One phase replayed: the operations `ops` run from `start`. -/
private def phaseFrom (block : BlockContext) (start : Jaune.Body.Prefix) (ops : List BodyOperation) :
    BodyPhase :=
  match Body.runRecorded block start ops with
  | .ok (records, final) => ⟨records, final⟩
  | .error _ => ⟨[], start⟩

private theorem phaseFrom_of_ran {block : BlockContext} {start : Jaune.Body.Prefix}
    {ops : List BodyOperation} {phase : BodyPhase} (h : phase.Ran block start ops) :
    phaseFrom block start ops = phase := by
  unfold BodyPhase.Ran at h
  unfold phaseFrom
  rw [h]

/-- The five phases of a block body's result, each read from the previous phase's final
prefix, starting from the parent's state. -/
def Block.BodyRecord.phases (r : Block.BodyRecord) : BodyRun :=
  let pre := phaseFrom r.context (.init r.parent.state) (Body.preExecutionOperations r.context)
  let transactions := phaseFrom r.context pre.final (Jaune.Body.transactionOperations r.transactions)
  let withdrawals := phaseFrom r.context transactions.final
    (Body.withdrawalOperations r.context (r.transactions.length + 1) r.block.withdrawals)
  let requests := phaseFrom r.context withdrawals.final
    (Body.requestOperations r.context (r.transactions.length + 1))
  let finish := phaseFrom r.context requests.final (Body.finalOperations r.context r.block.ommers)
  ⟨r.transactions, pre, transactions, withdrawals, requests, finish⟩

/-- Any record of the five phases of a result of `BlockRun.run` is that result's phases. -/
theorem Block.BodyRecord.eq_phases_of_bodyRoots {fork : Fork} {parent : BlockChain} {block : Block}
    {r : Block.BodyRecord} {body : BodyRun} (executed : Block.runBodyRecorded fork parent block = .ok r)
    (roots : BodyRoots r.context r.parent.state block.transactions block.ommers block.withdrawals
      r.final body) :
    body = r.phases := by
  unfold Block.runBodyRecorded at executed
  obtain ⟨decoded, hd, executed⟩ := Except.bind_eq_ok executed
  obtain ⟨⟨ops, final⟩, _, executed⟩ := Except.bind_eq_ok executed
  cases executed
  have hdec : body.decoded = decoded := by
    have h := roots.decoded
    simp only [Block.BodyRecord.context] at h
    rw [hd] at h
    exact (Except.ok.inj h).symm
  obtain ⟨bodyDecoded, pre, transactions, withdrawals, requests, finish⟩ := body
  simp only at hdec
  subst hdec
  have hpre := phaseFrom_of_ran roots.pre
  have htxs := phaseFrom_of_ran roots.transactions
  have hwds := phaseFrom_of_ran roots.withdrawals
  have hreq := phaseFrom_of_ran roots.requests
  have hfin := phaseFrom_of_ran roots.finish
  simp only at hpre htxs hwds hreq hfin
  simp only [Block.BodyRecord.phases]
  rw [hpre, htxs, hwds, hreq, hfin]

/-- A result of `BlockRun.run` has its phases as its `BodyRoots` record, with the records of
the phases, in order, being the result's records. -/
theorem Block.BodyRecord.phases_bodyRoots {fork : Fork} {parent : BlockChain} {block : Block}
    {r : Block.BodyRecord} (executed : Block.runBodyRecorded fork parent block = .ok r) :
    BodyRoots r.context r.parent.state block.transactions block.ommers block.withdrawals r.final
        r.phases ∧
      r.phases.records = r.operationResults := by
  have executed' := executed
  unfold Block.runBodyRecorded at executed'
  obtain ⟨decoded, hd, executed'⟩ := Except.bind_eq_ok executed'
  obtain ⟨⟨ops, final⟩, hr, executed'⟩ := Except.bind_eq_ok executed'
  cases executed'
  obtain ⟨body, roots, records⟩ := BodyRoots.of_run hd hr
  have heq := Block.BodyRecord.eq_phases_of_bodyRoots executed roots
  subst heq
  exact ⟨roots, records⟩

/-- On a result of `BlockRun.run`, a record of the five phases is exactly its phases. -/
theorem Block.BodyRecord.bodyRoots_iff {fork : Fork} {parent : BlockChain} {block : Block}
    {r : Block.BodyRecord} {body : BodyRun} (executed : Block.runBodyRecorded fork parent block = .ok r) :
    BodyRoots r.context r.parent.state block.transactions block.ommers block.withdrawals
        r.final body ↔
      body = r.phases := by
  constructor
  · exact Block.BodyRecord.eq_phases_of_bodyRoots executed
  · rintro rfl
    exact (Block.BodyRecord.phases_bodyRoots executed).1

/-- The records of a result's phases, in order, are the result's records. -/
theorem Block.BodyRecord.phases_records {fork : Fork} {parent : BlockChain} {block : Block}
    {r : Block.BodyRecord} (executed : Block.runBodyRecorded fork parent block = .ok r) :
    r.phases.records = r.operationResults :=
  (Block.BodyRecord.phases_bodyRoots executed).2

/-- The phase view preserves the entered roots of the recorded body. -/
theorem Block.BodyRecord.phases_roots {fork : Fork} {parent : BlockChain} {block : Block}
    {r : Block.BodyRecord} (ran : Block.runBodyRecorded fork parent block = .ok r) :
    r.phases.roots = r.roots := by
  simp only [BodyRun.roots, Block.BodyRecord.roots, Block.BodyRecord.phases_records ran]

/-- The phase view preserves calls and kept calls of the recorded body. -/
theorem Block.BodyRecord.phases_calls {fork : Fork} {parent : BlockChain} {block : Block}
    {r : Block.BodyRecord} (ran : Block.runBodyRecorded fork parent block = .ok r) :
    r.phases.calls = r.calls ∧ r.phases.keptCalls = r.keptCalls := by
  simp only [BodyRun.calls, BodyRun.keptCalls, Block.BodyRecord.calls, Block.BodyRecord.keptCalls,
    Block.BodyRecord.phases_roots ran, and_self]

end Jaune
