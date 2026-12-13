import Jaune.FrameRun.Order
import Jaune.FrameRun.Adequacy
import Jaune.Run.Block
import Jaune.Transaction
import Jaune.Run.InterimResult
import Jaune.Run.InterimResultFacts

/-!
# `Exec`-free restatements over the checked frame sequence (goal `jaune-shape-and-names-v1`, G2b)

The checked derivation facts that `Checked.Frame.Run` did not already state, with the same
conclusions: the canonical derivation is inhabited, a failed execution retains no node, and the
same-frame continuation is reflexive, transitive and well-founded.
-/

namespace Jaune.Frame.Run

/-- Restates `Checked.Exec.nonempty`. -/
theorem nonempty (r : Frame.Running) : Nonempty (Frame.Run r (.exit (Frame.run r))) := ⟨canonical r⟩

/-- Restates `Checked.Exec.retainedNodes_eq_nil_of_failed`. -/
theorem retainedNodes_eq_nil_of_failed {r out} (t : Frame.Run r (.exit out))
    (h : Frame.rawFinished out = false) : retainedNodes t = [] := by
  simp [retainedNodes, h]

/-- Restates `Checked.Exec.committedFrames_eq_nil_of_failed`. -/
theorem committedFrames_eq_nil_of_failed {r out} (t : Frame.Run r (.exit out))
    (h : Frame.rawFinished out = false) : committedFrames t = [] := by
  simp [committedFrames, h]

theorem Node.Prefix.refl (a : Node) : a.Prefix a := ⟨.stop _, rfl, by simp⟩

/-- Restates `Checked.Exec.Deriv.ParentPrefix.trans` (and `snoc`, its one-step case). -/
theorem Node.Prefix.trans {a b c : Node} (first : a.Prefix b) (last : b.Prefix c) : a.Prefix c := by
  rcases a with ⟨r, out, t⟩
  rcases b with ⟨s, u, q⟩
  rcases c with ⟨w, v, x⟩
  obtain ⟨p, hu, e⟩ := first
  obtain ⟨p', hv, e'⟩ := last
  dsimp only at hu hv p p' e e'
  subst hu hv
  exact ⟨append p p', rfl, by rw [e, e', append_assoc]⟩

private theorem mem_spine {r out} (t : Frame.Run r (.exit out)) (b : Node) (h : b ∈ spine t) :
    b = ⟨r, out, t⟩ ∨ Node.lt b ⟨r, out, t⟩ := by
  cases t with
  | halt | callDoneEnd | callRanEnd => simp only [spine, List.mem_singleton] at h; exact .inl h
  | next hs rest | callDone _ _ hs rest | callRan _ _ _ hs rest =>
    rw [spine] at h
    rcases List.mem_cons.mp h with h | h
    · exact .inl h
    · refine .inr ?_
      rcases mem_spine rest b h with rfl | lt
      · exact .single (by simp [Node.Sub, Node.children])
      · exact .tail lt (by simp [Node.Sub, Node.children])
termination_by sizeOf t

/-- Restates `Checked.Exec.Deriv.ParentStep.prec` and `ParentStep.lt`: a proper same-frame
continuation is strictly below its start in the structural order. -/
theorem Node.Prefix.lt {a b : Node} (h : a.Prefix b) (ne : b ≠ a) : Node.lt b a := by
  rcases a with ⟨r, out, t⟩
  rcases (mem_spine t b ((Node.prefix_iff_mem_spine _ b).mp h)) with eq | lt
  · exact absurd eq ne
  · exact lt

end Jaune.Frame.Run

namespace Jaune

/-- A top-level message call that ran code: the call as posed, the machine at the first
instruction of the called code, and the fact that entering the call gives that machine. -/
structure TopLevel.Execution where
  /-- The call as posed: its message, and the checkpoint to fall back to if it fails. -/
  frame : Frame
  /-- The machine at the first instruction of the called code. -/
  running : Frame.Running
  /-- Entering the call from its checkpoint reaches code, at `running`. -/
  entered : enterWith frame frame.checkpoint = .run running

def TopLevel.Execution.ofEntry (frame : Frame) (running : Frame.Running)
    (entered : enterWith frame frame.checkpoint = .run running) : TopLevel.Execution :=
  ⟨frame, running, entered⟩

/-- How the called code stopped, before settlement. -/
def TopLevel.Execution.outcome (execution : TopLevel.Execution) : Except Fault Frame.Exit :=
  Frame.run execution.running

/-- The whole execution of the called code, nested calls included. -/
def TopLevel.Execution.run (execution : TopLevel.Execution) :
    Frame.Run execution.running (.exit execution.outcome) :=
  Frame.Run.canonical execution.running

def TopLevel.Execution.settled (execution : TopLevel.Execution) : Except Fault Frame.Result :=
  execution.outcome >>= settle execution.frame

/-- The execution's own settlement can roll back a successful raw execution, including code deposit. -/
def TopLevel.Execution.frames (execution : TopLevel.Execution) : List Frame.Run.Kept :=
  if Frame.settlementCommits execution.frame execution.outcome then execution.run.committedFrames else []

theorem TopLevel.Execution.frames_of_failed {execution : TopLevel.Execution}
    (failed : Frame.settlementCommits execution.frame execution.outcome = false) : execution.frames = [] := by
  simp [TopLevel.Execution.frames, failed]

theorem TopLevel.Execution.frames_of_success {execution : TopLevel.Execution}
    (success : Frame.settlementCommits execution.frame execution.outcome = true) :
    execution.frames = execution.run.committedFrames := by
  simp [TopLevel.Execution.frames, success]

/-- The code execution a top-level frame enters, from its checkpoint; none when the frame finishes at
entry, such as a precompile. -/
def Frame.topLevelExecution? (frame : Frame) : Option TopLevel.Execution :=
  match entered : enterWith frame frame.checkpoint with
  | .run running => some ⟨frame, running, entered⟩
  | .done _ => none

theorem Frame.topLevelExecution?_eq_some {frame : Frame} {execution : TopLevel.Execution}
    (entry : frame.topLevelExecution? = some execution) :
    ∃ running, ∃ entered : enterWith frame frame.checkpoint = .run running,
      execution = TopLevel.Execution.ofEntry frame running entered := by
  unfold Frame.topLevelExecution? at entry
  split at entry
  · next running entered => exact ⟨running, entered, (Option.some.inj entry).symm⟩
  · cases entry

/-- An execution's frame enters the execution itself. -/
theorem TopLevel.Execution.frame_topLevelExecution? (execution : TopLevel.Execution) :
    execution.frame.topLevelExecution? = some execution := by
  unfold Frame.topLevelExecution?
  split
  · next running entered =>
    obtain ⟨frame, running', entered'⟩ := execution
    have same : Frame.Entry.run running = .run running' := entered.symm.trans entered'
    cases same
    rfl
  · next result done => exact absurd (done.symm.trans execution.entered) (by simp)

/-- A refusal or a completion at entry, such as a precompile, contributes no code execution. -/
def TopLevel.Result.execution? : TopLevel.Result → Option TopLevel.Execution
  | .refused _ => none
  | .frame f _ _ => f.topLevelExecution?

def TopLevel.Result.frames (run : TopLevel.Result) : List Frame.Run.Kept :=
  run.execution?.toList.flatMap TopLevel.Execution.frames

theorem Frame.runTop_settled {frame : Frame} {result : Frame.Result} {execution : TopLevel.Execution}
    (accepted : frame.runTop = .ok result) (entry : frame.topLevelExecution? = some execution) :
    execution.settled = .ok result := by
  obtain ⟨running, started, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  rw [Frame.runTop_eq, started] at accepted
  exact accepted

/-- An entered execution settles to the result held by the successful message that supplied it. -/
theorem TopLevel.run_execution_settled {input : TopLevel.Input} {run : TopLevel.Result} {execution : TopLevel.Execution}
    (accepted : TopLevel.run input = .ok run) (entry : run.execution? = some execution) :
    ∃ result refund, run = .frame execution.frame refund result ∧ execution.settled = .ok result := by
  unfold TopLevel.run at accepted
  obtain ⟨prepared, _, accepted⟩ := Except.bind_eq_ok accepted
  cases preparation : prepared.toPreparation with
  | refused => rw [preparation] at accepted; cases accepted; cases entry
  | frame frame refund =>
    rw [preparation] at accepted
    cases acceptedFrame : frame.runTop with
    | error err => simp [TopLevel.Preparation.run, acceptedFrame, Except.map] at accepted
    | ok result =>
      simp only [TopLevel.Preparation.run, acceptedFrame, Except.map, Except.ok.injEq] at accepted
      subst run
      have entered : frame.topLevelExecution? = some execution := entry
      have settled := Frame.runTop_settled acceptedFrame entered
      obtain ⟨running, _, rfl⟩ := Frame.topLevelExecution?_eq_some entered
      exact ⟨result, refund, rfl, settled⟩

/-- The executions of a successful message come from that run's sole possible code entry. -/
def MessageExecutions (input : TopLevel.Input) (run : TopLevel.Result) (executions : List TopLevel.Execution) : Prop :=
  TopLevel.run input = .ok run ∧ executions = run.execution?.toList

theorem exists_messageExecutions {input run} (accepted : TopLevel.run input = .ok run) :
    ∃ executions, MessageExecutions input run executions := ⟨_, accepted, rfl⟩

theorem MessageExecutions.atMostOne {input run executions} (h : MessageExecutions input run executions) :
    executions.length ≤ 1 := by
  obtain ⟨_, rfl⟩ := h
  cases run.execution? <;> simp

def Transaction.Result.frames (transaction : Transaction.Result) : List Frame.Run.Kept :=
  transaction.messageResult.frames

/-- The transaction's sender, final observations and executions come from the same run. -/
def TransactionExecutions (block : BlockContext) (start : State) (input : BlockOutput) (tx : Jaune.Transaction)
    (index : Nat) (state : State) (output : BlockOutput) (sender : Address) (executions : List TopLevel.Execution) : Prop :=
  ∃ run, Transaction.run block start input tx index = .ok (run, output) ∧ run.state = state ∧
    run.sender = sender ∧ MessageExecutions run.entry run.messageResult executions

theorem Transaction.run_messageExecutions {block start input tx index run output}
    (accepted : Transaction.run block start input tx index = .ok (run, output)) :
    MessageExecutions run.entry run.messageResult run.messageResult.execution?.toList := by
  unfold Transaction.run at accepted
  obtain ⟨_, _, accepted⟩ := Except.bind_eq_ok accepted
  obtain ⟨prepared, _, accepted⟩ := Except.bind_eq_ok accepted
  obtain ⟨message, executed, settled⟩ := Except.bind_eq_ok accepted
  unfold Transaction.settle at settled
  obtain ⟨_, _, settled⟩ := Except.bind_eq_ok settled
  cases settled
  exact ⟨Except.mapError_eq_ok_iff.mp executed, rfl⟩

theorem exists_transactionExecutions {block start input tx index state output}
    (accepted : (Transaction.run block start input tx index).map (fun (run, next) => (run.state, next)) =
      .ok (state, output)) :
    ∃ sender executions, TransactionExecutions block start input tx index state output sender executions := by
  cases executed : Transaction.run block start input tx index with
  | error => simp [executed, Except.map] at accepted
  | ok pair =>
    rcases pair with ⟨run, next⟩
    simp only [executed, Except.map, Except.ok.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    exact ⟨run.sender, _, run, executed, rfl, rfl, Transaction.run_messageExecutions executed⟩

def Body.OperationResult.execution? : Body.OperationResult → Option TopLevel.Execution
  | .systemCall _ _ run | .requestCall _ _ _ run => run.messageResult.execution?
  | .transaction run => run.messageResult.execution?
  | .withdrawals .. | .depositRequests .. | .rewards .. | .buildAccessList .. | .checkAccessListLimit => none

def Block.BodyRecord.executions (run : Block.BodyRecord) : List TopLevel.Execution := run.operationResults.filterMap Body.OperationResult.execution?

def Block.BodyRecord.frames (run : Block.BodyRecord) : List Frame.Run.Kept := run.executions.flatMap TopLevel.Execution.frames

/-- The sender refund and coinbase fee are credited before self-destruct settlement. The
touched-account sweep runs on the resulting world. -/
theorem Transaction.settle_state (admitted : Transaction.Admitted) (prepared : Transaction.Prepared)
    (tx : Jaune.Transaction) (index : Nat) (message : TopLevel.Result)
    {record : Transaction.Result} {output : BlockOutput}
    (accepted : settle admitted prepared tx index message = .ok (record, output)) :
    let block := prepared.input.message.context.block
    let effects := message.settlement prepared.input
    let refund := record.gasSettlement.gasLeft * prepared.effectiveGasPrice
    let fee := record.gasSettlement.gasUsed * (prepared.effectiveGasPrice - block.baseFeePerGas)
    record.state = sweepTouchedAccounts block.rules effects.touchedAccounts.toList
      (settleSelfDestructs block.rules effects.accountsToDelete.toList
        ((effects.state.addBalance prepared.sender (Jaune.Nat.toU256 refund)).addBalance
          block.coinbase (Jaune.Nat.toU256 fee))) := by
  unfold settle at accepted
  obtain ⟨_, _, accepted⟩ := Except.bind_eq_ok accepted
  cases accepted
  rfl

/-- Admission reads only the block output's gas counters. -/
theorem checkTransaction_congr {block : BlockContext} {state : State} {b b' : BlockOutput}
    (tx : Jaune.Transaction) (hg : b.blockGasUsed = b'.blockGasUsed)
    (hs : b.blockStateGasUsed = b'.blockStateGasUsed) (hb : b.blobGasUsed = b'.blobGasUsed) :
    checkTransaction block state b tx = checkTransaction block state b' tx := by
  unfold checkTransaction checkTransactionGasLimits
  rw [hg, hs, hb]

/-- Admission and execution use the starting world and the output summary. The signed
record is independent of the other accumulated block output. -/
theorem Transaction.run_summary {block : BlockContext} {state : State} {b b' : BlockOutput}
    (tx : Jaune.Transaction) (index : Nat) (summary : outputSummary b = outputSummary b') :
    (fun (record, next) => (record, outputSummary next)) <$> run block state b tx index =
      (fun (record, next) => (record, outputSummary next)) <$> run block state b' tx index := by
  simp only [outputSummary, Prod.mk.injEq] at summary
  obtain ⟨hg, hs, hc, hb, hr⟩ := summary
  unfold run Transaction.admit Transaction.prepare Transaction.settle
  simp only [map_bind, bind_assoc, Except.ok_bind', pure_bind]
  rw [checkTransaction_congr (b := {b with
    transactionsTrie := b.transactionsTrie.insert (Rlp.Item.bytes (Jaune.Nat.toBytes index)).toBytes tx})
    (b' := {b' with transactionsTrie := b'.transactionsTrie.insert (Rlp.Item.bytes (Jaune.Nat.toBytes index)).toBytes tx})
    tx hg hs hb]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    bind_congr fun _ => bind_congr fun _ => ?_
  simp only [Functor.map, pure, Except.pure, Except.map, outputSummary, BlockOutput.withGasSettlement,
    receiptsRead_insert, hg, hs, hc, hb, hr]

/-- A signed transaction's block output: its gas settlement, its trie entries at its index and
its logs, beside the rebuilt access-list builder. -/
theorem Transaction.run_output {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {out : BlockOutput}
    (h : Transaction.run block state bout tx index = .ok (run, out)) :
    out = { bout.withGasSettlement run.gasSettlement run.blobGasUsed with
      transactionsTrie := bout.transactionsTrie.insert (rlpKey index) tx
      receiptKeys := bout.receiptKeys ++ [rlpKey index]
      receiptsTrie := bout.receiptsTrie.insert (rlpKey index) run.receipt
      blockLogs := bout.blockLogs ++ run.receipt.2.logs
      blockAccessListBuilder := out.blockAccessListBuilder } := by
  unfold Transaction.run at h
  obtain ⟨admitted, ha, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, _, hs⟩ := Except.bind_eq_ok h
  have hab : admitted.blockOutput = {bout with
      transactionsTrie := bout.transactionsTrie.insert (rlpKey index) tx} := by
    unfold Transaction.admit at ha
    obtain ⟨_, hb, ha⟩ := Except.bind_eq_ok ha
    obtain ⟨_, _, ha⟩ := Except.bind_eq_ok ha
    obtain ⟨⟨_, _⟩, _, ha⟩ := Except.bind_eq_ok ha
    obtain ⟨⟨_, _, _, _⟩, _, ha⟩ := Except.bind_eq_ok ha
    cases hb
    cases ha
    rfl
  have hpb : prepared.blockOutput = admitted.blockOutput := by
    unfold Transaction.prepare at hp
    obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
    cases target : tx.type.to? <;> simp only [target, pure, Except.pure] at hp <;> cases hp <;> rfl
  unfold Transaction.settle at hs
  obtain ⟨_, _, hs⟩ := Except.bind_eq_ok hs
  cases hs
  simp only [hpb, hab]
  rfl

/-- A transaction at the next index adds its receipt at that index, appends its logs and enters
the transaction under the same key. -/
theorem Body.InterimResult.Receipts.step_transaction {block : BlockContext} {p q : Jaune.Body.InterimResult}
    {tx : Jaune.Transaction} {n : Nat} {rcpts : List (Fin 5 × Receipt)} (hp : p.Receipts n rcpts)
    (h : Body.step block p (.transaction tx n) = .ok q) :
    ∃ receipt, q.Receipts (n + 1) (rcpts ++ [receipt]) ∧ q.logs = p.logs ++ receipt.2.logs ∧
      q.transactionsTrie = p.transactionsTrie.insert (rlpKey n) tx := by
  simp only [Body.step, Body.stepWith] at h
  obtain ⟨⟨run, out⟩, ht, h⟩ := Except.bind_eq_ok h
  cases h
  have hq := Transaction.run_output ht
  have hk : out.receiptKeys = p.receiptKeys ++ [rlpKey n] := congrArg BlockOutput.receiptKeys hq
  have htr : out.receiptsTrie = p.receiptsTrie.insert (rlpKey n) run.receipt :=
    congrArg BlockOutput.receiptsTrie hq
  refine ⟨run.receipt, ⟨?_, ?_, ?_⟩, congrArg BlockOutput.blockLogs hq,
    congrArg BlockOutput.transactionsTrie hq⟩
  · change out.receiptKeys = _
    rw [hk, hp.keys, List.range_succ, List.map_append]
    rfl
  · simp [hp.length]
  · intro i hi
    change out.receiptsTrie[rlpKey i]? = _
    rw [htr]
    simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
    have hlen := hp.length
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hin : i = n
    · subst hin
      simp only [↓reduceIte]
      rw [List.getElem_append_right (by omega)]
      simp [hlen]
    · have hne : rlpKey n ≠ rlpKey i := fun e => hin (rlpKey_injective e).symm
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by omega)]
      exact hp.get i (by omega)

/-! ### Legacy gas accounting -/

/-- Under rules without state gas, a signed transaction's settlement charges the block what it
charges the sender, and no state gas. -/
theorem Transaction.run_legacyGas {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {out : BlockOutput}
    (hnone : block.rules.stateGas = none)
    (h : Transaction.run block state bout tx index = .ok (run, out)) :
    run.gasSettlement.executionGasUsed = run.gasSettlement.gasUsed ∧
      run.gasSettlement.stateGasUsed = 0 := by
  unfold Transaction.run at h
  obtain ⟨admitted, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, _, hs⟩ := Except.bind_eq_ok h
  have hb : prepared.input.message.context.block = block := by
    unfold Transaction.prepare at hp
    obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
    cases target : tx.type.to? <;> simp only [target, pure, Except.pure] at hp <;> cases hp <;> rfl
  unfold Transaction.settle at hs
  obtain ⟨_, _, hs⟩ := Except.bind_eq_ok hs
  cases hs
  dsimp only
  rw [hb]
  exact settleTransactionGas_none_invariants hnone _ _ _ _ _ _

/-- Under rules without state gas every operation keeps the legacy relation between the block
counters. -/
theorem Body.step_legacyGasAccounting {block : BlockContext} {p q : Jaune.Body.InterimResult} {op : BodyOperation}
    (hnone : block.rules.stateGas = none) (hp : p.toBlockOutput.LegacyGasAccounting)
    (h : Body.step block p op = .ok q) : q.toBlockOutput.LegacyGasAccounting := by
  cases op with
  | transaction tx index =>
    simp only [Body.step, Body.stepWith] at h
    obtain ⟨⟨run, out⟩, ht, h⟩ := Except.bind_eq_ok h
    cases h
    change out.LegacyGasAccounting
    rw [Transaction.run_output ht]
    exact BlockOutput.LegacyGasAccounting.withGasSettlement hp (Transaction.run_legacyGas hnone ht) run.blobGasUsed
  | systemCall address data index =>
    simp only [Body.step, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; exact hp
  | withdrawals ws index =>
    simp only [Body.step, Body.stepWith] at h
    cases h; exact hp
  | depositRequests =>
    simp only [Body.step, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; exact hp
  | requestCall type address index =>
    simp only [Body.step, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; exact hp
  | rewards coinbase minerReward credits =>
    simp only [Body.step, Body.stepWith] at h
    cases h; exact hp
  | buildAccessList =>
    simp only [Body.step, Body.stepWith] at h
    cases h; exact hp
  | checkAccessListLimit =>
    simp only [Body.step, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; exact hp

theorem Body.fold_legacyGasAccounting {block : BlockContext} (hnone : block.rules.stateGas = none) :
    ∀ (ops : List BodyOperation) (p q : Jaune.Body.InterimResult), p.toBlockOutput.LegacyGasAccounting →
      ops.foldlM (Body.step block) p = .ok q → q.toBlockOutput.LegacyGasAccounting
  | [], p, q, hp, h => by cases h; exact hp
  | op :: ops, p, q, hp, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨p', hs, h⟩ := Except.bind_eq_ok h
    exact Body.fold_legacyGasAccounting hnone ops p' q (Body.step_legacyGasAccounting hnone hp hs) h

theorem Body.runStreaming_legacyGasAccounting {block : BlockContext} {state : State}
    (hnone : block.rules.stateGas = none)
    {txs : List (Bytes ⊕ Jaune.Transaction)} {ommers : List Header} {wds : List Withdrawal}
    {q : Jaune.Body.InterimResult} (h : Body.runStreaming block state txs ommers wds = .ok q) :
    q.toBlockOutput.LegacyGasAccounting := by
  unfold Body.runStreaming at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  exact Body.fold_legacyGasAccounting hnone _ (Jaune.Body.InterimResult.init state) _
    BlockOutput.init_legacyGasAccounting h

/-- Every operation except the access-list build and its limit check reads only the summary
for its operation record and the next summary. -/
theorem Body.stepRecorded_summary (block : BlockContext) {p p' : Jaune.Body.InterimResult} {op : BodyOperation}
    (noBuild : op ≠ .buildAccessList) (noLimit : op ≠ .checkAccessListLimit)
    (summary : p.summary = p'.summary) :
    (stepRecorded block p op).map (fun (record, next) => (record, next.summary)) =
      (stepRecorded block p' op).map (fun (record, next) => (record, next.summary)) := by
  have out : outputSummary p.toBlockOutput = outputSummary p'.toBlockOutput := congrArg Prod.snd summary
  have state : p.state = p'.state := congrArg Prod.fst summary
  simp only [Jaune.Body.InterimResult.summary, outputSummary, Jaune.Body.InterimResult.toBlockOutput, Prod.mk.injEq] at summary
  obtain ⟨_, hg, hs, hc, hb, hr⟩ := summary
  cases op with
  | buildAccessList => exact absurd rfl noBuild
  | checkAccessListLimit => exact absurd rfl noLimit
  | transaction tx index =>
    have same := Transaction.run_summary (block := block) (state := p'.state) tx index out
    simp only [stepRecorded, stepWith, state]
    revert same
    cases Transaction.run block p'.state p.toBlockOutput tx index <;>
      cases Transaction.run block p'.state p'.toBlockOutput tx index <;>
      intro same <;>
      simp_all [Except.map, bind, Except.bind, pure, Except.pure, Jaune.Body.InterimResult.summary]
  | systemCall address data index =>
    simp only [stepRecorded, stepWith, state]
    cases data with
    | error => rfl
    | ok bytes =>
      simp only [bind, Except.bind]
      cases SystemCall.run block p'.state address (p'.state.getCode address) bytes with
      | error => rfl
      | ok run =>
        simp only [Except.mapError, Except.map, pure, Except.pure, Jaune.Body.InterimResult.summary, outputSummary,
          Jaune.Body.InterimResult.toBlockOutput, hg, hs, hc, hb, hr]
  | withdrawals ws index =>
    simp only [stepRecorded, stepWith, state, Except.map, pure, Except.pure, Jaune.Body.InterimResult.summary,
      outputSummary, Jaune.Body.InterimResult.toBlockOutput, hg, hs, hc, hb, hr]
  | depositRequests =>
    have deposits : parseDepositRequests p.toBlockOutput = parseDepositRequests p'.toBlockOutput :=
      parseDepositRequests_congr hr
    simp only [stepRecorded, stepWith, deposits]
    cases parseDepositRequests p'.toBlockOutput with
    | error => rfl
    | ok bytes =>
      simp only [bind, Except.bind, Except.map, pure, Except.pure, Jaune.Body.InterimResult.summary,
        outputSummary, Jaune.Body.InterimResult.toBlockOutput, state, hg, hs, hc, hb, hr]
  | requestCall kind address index =>
    simp only [stepRecorded, stepWith, state]
    cases SystemCall.runChecked block p'.state address [] with
    | error => rfl
    | ok run =>
      simp only [bind, Except.bind, Except.map, pure, Except.pure, Jaune.Body.InterimResult.summary,
        outputSummary, Jaune.Body.InterimResult.toBlockOutput, hg, hs, hc, hb, hr]
  | rewards coinbase minerReward credits =>
    simp only [stepRecorded, stepWith, state, Except.map, pure, Except.pure, Jaune.Body.InterimResult.summary,
      outputSummary, Jaune.Body.InterimResult.toBlockOutput, hg, hs, hc, hb, hr]

/-- Starting summaries determine the recorded operations and the final summary when the
schedule omits the two operations that read the accumulated access list. -/
theorem Body.runRecorded_summary (block : BlockContext) (ops : List BodyOperation) (p p' : Jaune.Body.InterimResult)
    (schedule : ∀ op ∈ ops, op ≠ .buildAccessList ∧ op ≠ .checkAccessListLimit)
    (summary : p.summary = p'.summary) :
    (runRecorded block p ops).map (fun recorded => (recorded.records, recorded.final.summary)) =
      (runRecorded block p' ops).map (fun recorded => (recorded.records, recorded.final.summary)) := by
  induction ops generalizing p p' with
  | nil => simp only [runRecorded, Except.map, summary]
  | cons op ops ih =>
    obtain ⟨noBuild, noLimit⟩ := schedule op (List.mem_cons_self ..)
    have same := stepRecorded_summary block noBuild noLimit summary
    simp only [runRecorded]
    generalize stepRecorded block p op = left at same ⊢
    generalize stepRecorded block p' op = right at same ⊢
    rcases left with err | ⟨record, next⟩ <;> rcases right with err' | ⟨record', next'⟩ <;>
      simp only [Except.map, Except.ok.injEq, Except.error.injEq, Prod.mk.injEq] at same
    · cases same; rfl
    · cases same
    · cases same
    · obtain ⟨rfl, sameSummary⟩ := same
      have tail := ih next next' (fun op member => schedule op (List.mem_cons_of_mem _ member)) sameSummary
      simp only [bind, Except.bind]
      generalize runRecorded block next ops = left at tail ⊢
      generalize runRecorded block next' ops = right at tail ⊢
      rcases left with err | ⟨records, final⟩ <;> rcases right with err' | ⟨records', final'⟩ <;>
        simp only [Except.map, Except.ok.injEq, Except.error.injEq, Prod.mk.injEq] at tail
      · cases tail; rfl
      · cases tail
      · cases tail
      · obtain ⟨rfl, finalEq⟩ := tail
        simp only [Except.map, pure, Except.pure, finalEq]

/-- The streaming fold preserves the recording run's final interim result and its first failure. -/
theorem Body.runRecorded_final (block : BlockContext) (p : Jaune.Body.InterimResult) (ops : List BodyOperation) :
    (runRecorded block p ops).map Body.RecordedResult.final = ops.foldlM (step block) p := by
  induction ops generalizing p with
  | nil => rfl
  | cons op ops ih =>
    rw [runRecorded, List.foldlM_cons, ← stepRecorded_next]
    rcases stepRecorded block p op with err | ⟨record, next⟩
    · rfl
    · change _ = ops.foldlM (step block) next
      rw [← ih next]
      simp only [bind, Except.bind]
      cases runRecorded block next ops <;> rfl

/-- Run the second part of a schedule from the interim result that the first part produced. -/
theorem Body.runRecorded_append (block : BlockContext) (p : Jaune.Body.InterimResult) (xs ys : List BodyOperation) :
    runRecorded block p (xs ++ ys) = (do
      let left ← runRecorded block p xs
      let right ← runRecorded block left.final ys
      pure ⟨left.records ++ right.records, right.final⟩) := by
  induction xs generalizing p with
  | nil =>
    simp only [List.nil_append, runRecorded, bind, Except.bind]
    cases runRecorded block p ys <;> rfl
  | cons op xs ih =>
    rw [List.cons_append, runRecorded, runRecorded]
    rcases stepRecorded block p op with err | ⟨record, next⟩
    · rfl
    · simp only [bind, Except.bind]
      rw [ih next]
      rcases runRecorded block next xs with err | ⟨records, mid⟩
      · rfl
      · simp only [bind, Except.bind, pure, Except.pure]
        cases runRecorded block mid ys <;> rfl

/-- The code executions the recorded operations entered, in order. -/
def Body.RecordedResult.executions (recorded : Body.RecordedResult) : List TopLevel.Execution :=
  recorded.records.filterMap Body.OperationResult.execution?

def Body.RecordedResult.frames (recorded : Body.RecordedResult) : List Frame.Run.Kept :=
  recorded.executions.flatMap TopLevel.Execution.frames

/-- A recorded run of two lists of operations is a recorded run of the first, then one of the
second from where the first ended. -/
theorem Body.runRecorded_split {block start opsLeft opsRight} {recorded : Body.RecordedResult}
    (accepted : runRecorded block start (opsLeft ++ opsRight) = .ok recorded) :
    ∃ left right : Body.RecordedResult, runRecorded block start opsLeft = .ok left ∧
      runRecorded block left.final opsRight = .ok right ∧
      recorded.records = left.records ++ right.records ∧ recorded.final = right.final := by
  rw [runRecorded_append] at accepted
  obtain ⟨left, hleft, accepted⟩ := Except.bind_eq_ok accepted
  obtain ⟨right, hright, accepted⟩ := Except.bind_eq_ok accepted
  cases accepted
  exact ⟨left, right, hleft, hright, rfl, rfl⟩

/-- Where the streaming fold accepts, the recorded run accepts and ends at the same interim result. -/
theorem Body.runRecorded_of_fold {block start ops final}
    (accepted : ops.foldlM (Body.step block) start = .ok final) :
    ∃ recorded, Body.runRecorded block start ops = .ok recorded ∧ recorded.final = final := by
  rw [← Body.runRecorded_final] at accepted
  cases execution : Body.runRecorded block start ops with
  | error => rw [execution] at accepted; cases accepted
  | ok recorded =>
    rw [execution] at accepted
    exact ⟨recorded, rfl, Except.ok.inj accepted⟩

/-- A block body's recorded operations, read as its five phases. -/
structure Block.BodyRecord.Phases where
  decoded : List Jaune.Transaction
  pre : Body.RecordedResult
  transactions : Body.RecordedResult
  withdrawals : Body.RecordedResult
  requests : Body.RecordedResult
  finish : Body.RecordedResult

def Block.BodyRecord.Phases.records (run : Block.BodyRecord.Phases) : List Body.OperationResult :=
  run.pre.records ++ run.transactions.records ++ run.withdrawals.records ++ run.requests.records ++ run.finish.records

def Block.BodyRecord.Phases.executions (run : Block.BodyRecord.Phases) : List TopLevel.Execution := run.records.filterMap Body.OperationResult.execution?

def Block.BodyRecord.Phases.frames (run : Block.BodyRecord.Phases) : List Frame.Run.Kept := run.executions.flatMap TopLevel.Execution.frames

theorem Block.runBodyRecorded_final (fork : Fork) (parent : BlockChain) (block : Block) :
    (Block.runBodyRecorded fork parent block).map Block.BodyRecord.final =
      Block.runBody fork parent block := by
  unfold Block.runBodyRecorded Block.runBody Body.runStreaming
  dsimp only
  cases block.transactions.mapM (decodeTransaction (initBlockContext fork parent block.header).rules) with
  | error => rfl
  | ok decoded =>
    simp only [bind, Except.bind]
    rw [← Body.runRecorded_final]
    cases Body.runRecorded (initBlockContext fork parent block.header) (.init parent.state)
      (Body.operations (initBlockContext fork parent block.header) decoded block.ommers block.withdrawals) <;> rfl

/-- An accepted block has a Checked run whose final interim result supplied the accepted post-state. -/
theorem Block.exists_runBodyRecorded {ε : Type} {embed : TransitionError → ε} {fork : Fork}
    {parent post : BlockChain} {block : Block} {ommers : Unit → Except ε Unit}
    (accepted : BlockChain.runBlockWith embed fork parent block ommers = .ok post) :
    ∃ run, Block.runBodyRecorded fork parent block = .ok run ∧ run.final.state = post.state := by
  unfold BlockChain.runBlockWith at accepted
  obtain ⟨_, _, accepted⟩ := Except.bind_eq_ok accepted
  obtain ⟨_, _, accepted⟩ := Except.bind_eq_ok accepted
  rw [← Block.runBodyRecorded_final] at accepted
  cases executed : Block.runBodyRecorded fork parent block with
  | error => rw [executed] at accepted; cases accepted
  | ok run =>
    rw [executed] at accepted
    simp only [Except.map, Except.mapError, bind, Except.bind] at accepted
    obtain ⟨_, _, committed⟩ := Except.bind_eq_ok accepted
    cases committed
    exact ⟨run, rfl, rfl⟩

end Jaune
