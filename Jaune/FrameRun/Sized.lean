import Jaune.FrameRun.EnteredRoots

/-!
# Frame sizes bounded by gas

Every frame a run enters has calldata shorter than `2 ^ 63` bytes, and every child result a call
hands back has an output shorter than `2 ^ 63` bytes. Both follow from gas accounting, on every
fork without state gas.

* A top-level frame's calldata costs intrinsic gas within the transaction's gas limit, which fits
  in the block's gas limit, below `2 ^ 63` (`Transaction.run_root_calldata_length_lt`); a system
  call's calldata is a word or empty.
* An inner frame's calldata is a window of its caller's memory
  (`step_spawn_calldata_length_le_memory_size`), whose expansion the caller paid for. The caller's
  memory potential (its gas measure plus the cost of its memory) never exceeds its frame's
  entry gas, below `2 ^ 63` (`Frame.Run.visits_memoryPotential_le`).
* A child that ran code paid for its whole output from its own gas
  (`entered_code_output_cost`); a precompile's output is fixed-width, its input (identity) or
  bounded by its gas price (MODEXP, `Precompile.run_ok_output_length_lt_two_pow_63`).

The `2 ^ 256` calldata bound of `Frame.Running.Entered` and the `2 ^ 160` output bounds of
`Jaune.MessageCall.MemoryAccounting` stay as they are; these facts sit beside them.
-/

namespace Jaune

open Jaune

/-! ### A child's calldata lies in its caller's paid memory -/

private def CalldataPaid : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => f.message.context.calldata.length ≤ f.checkpoint.memory.size

private theorem extended_size_ge (s : Frame.State) (ii il oi ol : Nat) :
    il ≤ (s.extendMemoryForAccesses [(ii, il), (oi, ol)]).memory.size := by
  by_cases hz : il = 0
  · rw [hz]; exact Nat.zero_le _
  · have ha := memorySizeAfterAccess_access_le s.memory.size ii il hz
    exact (Nat.le_add_left il ii).trans (ha.trans (memorySizeAfterAccess_ge _ oi ol))

private theorem callPaid {ctx s gas value caller target addr transfer static ii il oi ol code disabled f p}
    (h : prepareCall.step ctx (Frame.State.extendMemoryForAccesses s [(ii, il), (oi, ol)]) gas value
      caller target addr transfer static ii il oi ol code disabled = .spawn f p) :
    f.message.context.calldata.length ≤ f.checkpoint.memory.size := by
  rw [prepareCall.step_spawn_data_length h, (prepareCall.step_spawn_call h).2.1]
  exact extended_size_ge s ii il oi ol

private theorem callStatePaid {ctx rules s gas reservoir value caller target addr transfer static
    ii il oi ol code disabled charged insufficient f p}
    (h : prepareCallAmsterdam.step ctx rules (Frame.State.extendMemoryForAccesses s [(ii, il), (oi, ol)])
      gas reservoir value caller target addr transfer static ii il oi ol code disabled charged
      insufficient = .spawn f p) :
    f.message.context.calldata.length ≤ f.checkpoint.memory.size := by
  unfold prepareCallAmsterdam.step at h
  split at h
  · simp only [bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals cases h
  · cases h
    change (Jaune.Array.sliceD _ ii il 0).length ≤ _
    rw [memory_slice_length]
    exact extended_size_ge s ii il oi ol

private theorem createPaid {ctx s value a i len f p}
    (h : prepareCreate.step ctx s value a i len = .spawn f p) :
    f.message.context.calldata.length ≤ f.checkpoint.memory.size := by
  simp only [prepareCreate.step, bind, Except.bind, pure, Except.pure, Except.assert,
    Frame.State.assertDynamic] at h
  repeat' split at h
  all_goals simp only [MessageOp.Outcome.ofExcept, MessageOp.Outcome.spawn.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h; simp [createMessage]

private theorem createStatePaid {ctx rules s value a i len f p}
    (h : prepareCreateAmsterdam.step ctx rules s value a i len = .spawn f p) :
    f.message.context.calldata.length ≤ f.checkpoint.memory.size := by
  simp only [prepareCreateAmsterdam.step, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals simp only [MessageOp.Outcome.ofExcept, MessageOp.Outcome.spawn.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h; simp [createMessage]

private theorem walkAny {α β : Type} {P : β → Prop} {x : Except (ExceptionalHalt × Frame.State) α}
    {k : α → Except (ExceptionalHalt × Frame.State) β}
    (h : ∀ a, Walk (fun _ => True) P (k a)) : Walk (fun _ => True) P (x >>= k) := by
  cases x with
  | error e => trivial
  | ok a => exact h a

private theorem ofExcept_paid {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : Walk (fun _ => True) CalldataPaid x) : CalldataPaid (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error p => trivial
  | ok o => exact hx

private theorem tail_paid {o : MessageOp.Outcome}
    (h : ∀ f p, o = .spawn f p → f.message.context.calldata.length ≤ f.checkpoint.memory.size) :
    CalldataPaid o := by
  cases o with
  | done r => trivial
  | spawn f p => exact h f p rfl

private theorem purePaid (o : MessageOp.Outcome) (h : CalldataPaid o) :
    Walk (ε := ExceptionalHalt) (fun _ => True) CalldataPaid (pure o) := h

local macro "paid_tail" : tactic => `(tactic|
  first | (apply tail_paid; exact fun _ _ h => callPaid h)
        | (apply tail_paid; exact fun _ _ h => callStatePaid h)
        | (apply tail_paid; exact fun _ _ h => createPaid h)
        | (apply tail_paid; exact fun _ _ h => createStatePaid h))

local macro "paid_walk" : tactic => `(tactic| repeat' (first
  | (with_reducible apply walkAny; intro a; try (guard_hyp a : _ × _; rcases a with ⟨_, _⟩); try dsimp only)
  | (apply purePaid; first | exact True.intro | paid_tail)
  | (apply (Walk.error_iff _).mpr; trivial)
  | paid_tail
  | split
  | trivial))

private theorem op_paid (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp) :
    CalldataPaid (MessageOp.step ctx s op) := by
  cases op <;> simp only [MessageOp.step]
  all_goals repeat' split
  all_goals apply ofExcept_paid; paid_walk

/-- A spawned child's calldata is no longer than the memory of the caller checkpoint it resumes:
a call's input window was expanded before the spawn, and a creation sends no calldata. -/
theorem step_spawn_calldata_length_le_memory_size {r : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} (h : step r = .ok (.spawn child p pc)) :
    child.message.context.calldata.length ≤ child.checkpoint.memory.size := by
  obtain ⟨x, hx⟩ := step_spawn_message h
  have post := op_paid r.context r.state x
  rw [hx] at post
  exact post

private theorem lt_two_pow_63_of_memoryCost {n : Nat} (h : calculateMemoryGasCost n < 2 ^ 63) :
    n < 2 ^ 63 := by
  by_contra hn
  have hm := calculateMemoryGasCost_mono (Nat.le_of_not_gt hn)
  have hlarge : 2 ^ 63 ≤ calculateMemoryGasCost (2 ^ 63) := by decide
  omega

/-- A spawn reserves the child's grant and the caller checkpoint within the caller's potential. -/
private theorem step_spawn_potential {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (h : step r = .ok (.spawn child p pc)) (hn : r.context.block.rules.stateGas = none) :
    Machine.memoryPotential child.checkpoint.machine + child.message.gas ≤
        Machine.memoryPotential r.state.machine ∧
      ReturnTarget.MemoryPaid p.target child.checkpoint.memory.size :=
  step_memory_accounting_output r hn h

/-- A spawned child's calldata is shorter than `2 ^ 63` bytes when its caller's memory potential
is below `2 ^ 63`, on a fork without state gas. -/
theorem step_spawn_calldata_length_lt_two_pow_63 {r : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} (h : step r = .ok (.spawn child p pc)) (hn : r.context.block.rules.stateGas = none)
    (hpot : Machine.memoryPotential r.state.machine < 2 ^ 63) :
    child.message.context.calldata.length < 2 ^ 63 := by
  have ha := (step_spawn_potential h hn).1
  have hcost : calculateMemoryGasCost child.checkpoint.memory.size ≤
      Machine.memoryPotential child.checkpoint.machine := Nat.le_add_left _ _
  exact (step_spawn_calldata_length_le_memory_size h).trans_lt
    (lt_two_pow_63_of_memoryCost (by omega))

/-! ### Precompile outputs -/

/-- A precompile exit at entry has an output shorter than `2 ^ 63` bytes, given the message's
calldata and gas bounds. -/
theorem enter_native_ok_output_length_lt_two_pow_63 {f : Frame} {world : World} {adr : Address}
    {exit : Frame.Exit} (h : runPrecompile (Frame.entered f f.startState world) adr = .ok exit)
    (hdata : f.message.context.calldata.length < 2 ^ 63) (hgas : f.message.gas < 2 ^ 63) :
    exit.output.length < 2 ^ 63 := by
  unfold runPrecompile at h
  cases hp : Precompile.run (Frame.entered f f.startState world).precompileInput adr with
  | ok cost output =>
    rw [hp] at h; cases h
    exact Precompile.run_ok_output_length_lt_two_pow_63 hp hdata hgas
  | error reason cost =>
    rw [hp] at h
    cases reason <;> cases h <;> exact (by decide : 0 < 2 ^ 63)

private theorem enter_done_output_lt {f : Frame} {r : Frame.Result} (h : enter f = .done (.ok r))
    (hdata : f.message.context.calldata.length < 2 ^ 63) (hgas : f.message.gas < 2 ^ 63) :
    r.output.length < 2 ^ 63 := by
  unfold enter enterWith at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · simp only [Frame.Entry.done.injEq] at h
        obtain ⟨e, hr, hs⟩ := Except.bind_eq_ok h
        exact (settle_output_length_le hs).trans_lt (enter_native_ok_output_length_lt_two_pow_63 hr hdata hgas)
      · cases h
    · cases h

/-! ### A child's result -/

private theorem childResult_output_lt {child : Frame} {x : Except Fault Frame.Result}
    (hc : Frame.ChildResult child x) (hn : child.message.context.block.rules.stateGas = none)
    (hdata : child.message.context.calldata.length < 2 ^ 63) (hgas : child.message.gas < 2 ^ 63)
    {res : Frame.Result} (hx : x = .ok res) : res.output.length < 2 ^ 63 := by
  cases hc with
  | done he => subst hx; exact enter_done_output_lt he hdata hgas
  | ran he =>
    obtain ⟨e, hxe, hs⟩ := Except.bind_eq_ok hx
    have hcost := entered_code_output_cost hn he hxe
    exact (settle_output_length_le hs).trans_lt (lt_two_pow_63_of_memoryCost (by omega))

/-- The result a call's child hands back, at entry or after its run, has an output shorter than
`2 ^ 63` bytes when the caller's memory potential is below `2 ^ 63`, on a fork without state gas.
This covers reverted outputs too. -/
theorem step_spawn_result_output_length_lt_two_pow_63 {r : Frame.Running} {child : Frame}
    {p : Pending} {pc : Nat} {res : Frame.Result} (h : step r = .ok (.spawn child p pc))
    (hn : r.context.block.rules.stateGas = none)
    (hpot : Machine.memoryPotential r.state.machine < 2 ^ 63)
    (hc : Frame.ChildResult child (.ok res)) : res.output.length < 2 ^ 63 := by
  have ha := (step_spawn_potential h hn).1
  have hrules : child.message.context.block.rules.stateGas = none := by
    obtain ⟨_, hx⟩ := step_spawn_message h
    rw [(MessageOp.step_spawn_context hx).1]; exact hn
  exact childResult_output_lt hc hrules (step_spawn_calldata_length_lt_two_pow_63 h hn hpot)
    (by omega) rfl

namespace Frame.Run

/-- The result the first step of a run hands its caller from a child, when that step calls. -/
def Head.childResult? : Head → Option (Except Fault Frame.Result)
  | .callDone _ res _ _ | .callDoneEnd _ res _ => some res
  | .callRan f _ raw _ _ | .callRanEnd f _ raw _ => some (raw >>= settle f)
  | .halt _ | .next .. => none

/-! ### Over a run -/

private theorem childResult_gasLeft_le {child : Frame} {result : Except Fault Frame.Result}
    (hc : Frame.ChildResult child result) {v : Frame.Result} (hv : result = .ok v) :
    v.gasLeft ≤ child.message.gas := by
  have hm : v.gasMeasure ≤ child.message.gas := by
    cases hc with
    | done he => subst hv; exact enter_done_gasLe he
    | @ran cr he =>
      cases hx : Frame.run cr with
      | error fault => rw [hx] at hv; contradiction
      | ok exit =>
        rw [hx] at hv
        have bound := Frame.runFueled_settledGasLe _ cr
          ((Frame.runFueled_run_sufficientFuel cr).trans (congrArg some hx))
        rw [enter_run_gasMeasure he] at bound
        exact settle_gasLe bound hv
  have hl : v.gasLeft ≤ v.gasMeasure := by
    change v.gasLeft ≤ v.gasLeft + v.stateGas.spilled + v.stateGas.committedSpill
    omega
  omega

/-- Without state gas, a caller resumes within its potential at the call. -/
private theorem resumeCaller_memoryPotential_le {r : Frame.Running} {child : Frame}
    {pending : Pending} {pc : Nat} {result : Except Fault Frame.Result} {s : Frame.State}
    (hn : r.context.block.rules.stateGas = none) (hs : step r = .ok (.spawn child pending pc))
    (hc : Frame.ChildResult child result)
    (hr : resumeCaller r.context.block.rules child pending result = .ok s) :
    Machine.memoryPotential s.machine ≤ Machine.memoryPotential r.state.machine := by
  obtain ⟨hpot, hw⟩ := step_spawn_potential hs hn
  cases result with
  | error fault => simp [resumeCaller] at hr
  | ok v =>
    have hg := childResult_gasLeft_le hc rfl
    simp only [resumeCaller] at hr
    rcases he : resume r.context.block.rules pending child.checkpoint v with
      f | ⟨reason, state⟩ | state <;> rw [he] at hr
    · contradiction
    · contradiction
    · cases hr
      have hb := resume_prepaid_memoryPotential hn he hw
      dsimp only at hb
      omega

private theorem enter_run_memoryPotential {f : Frame} {cr : Frame.Running} (h : enter f = .run cr) :
    Machine.memoryPotential cr.state.machine = f.message.gas := by
  obtain ⟨_, _, hm⟩ := Frame.enterWith_run (f := f) (start := f.startState) h
  have hmem : cr.state.machine.memory.size = 0 := by rw [hm]; rfl
  unfold Machine.memoryPotential
  rw [enter_run_gasMeasure h, hmem]
  rfl

private theorem entered_memoryPotential_lt {r : Frame.Running} (h : r.Entered) :
    Machine.memoryPotential r.state.machine < 2 ^ 63 := by
  unfold Machine.memoryPotential
  rw [h.memory, show calculateMemoryGasCost Memory.empty.size = 0 from rfl]
  exact h.gas

private theorem eventsFrom_bounds {r out} (t : Frame.Run r (.exit out)) (path kept frameStart enclosing counter) :
    ∀ v, Event.visit v ∈ eventsFrom t path kept frameStart enclosing counter →
      v.node.start.context.block = r.context.block ∧
        (r.context.block.rules.stateGas = none →
          Machine.memoryPotential v.node.start.state.machine ≤ Machine.memoryPotential r.state.machine) := by
  intro v hv
  cases t with
  | halt =>
    simp only [eventsFrom, List.mem_singleton, Event.visit.injEq] at hv
    subst hv; exact ⟨rfl, fun _ => Nat.le_refl _⟩
  | callDoneEnd =>
    simp only [eventsFrom, List.mem_singleton, Event.visit.injEq] at hv
    subst hv; exact ⟨rfl, fun _ => Nat.le_refl _⟩
  | next hs rest =>
    rw [eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact ⟨rfl, fun _ => Nat.le_refl _⟩
    · obtain ⟨hb, hp⟩ := eventsFrom_bounds rest _ _ _ _ _ v hv
      exact ⟨hb, fun hn => (hp hn).trans (step_memory_accounting_output r hn hs)⟩
  | callDone hs he hr rest =>
    rw [eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact ⟨rfl, fun _ => Nat.le_refl _⟩
    · obtain ⟨hb, hp⟩ := eventsFrom_bounds rest _ _ _ _ _ v hv
      exact ⟨hb, fun hn => (hp hn).trans (resumeCaller_memoryPotential_le hn hs (.done he) hr)⟩
  | callRan hs he child hr rest =>
    rw [eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact ⟨rfl, fun _ => Nat.le_refl _⟩
    · have hctx := step_spawn_enter_context hs he
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨hb, hp⟩ := eventsFrom_bounds child _ _ _ _ _ v hv
        refine ⟨hb.trans hctx.1, fun hn => ?_⟩
        have hgrant := (step_spawn_potential hs hn).1
        have hc := hp (by rw [hctx.1]; exact hn)
        rw [enter_run_memoryPotential he] at hc
        omega
      · rcases List.mem_cons.mp hv with hv | hv
        · cases hv
        · obtain ⟨hb, hp⟩ := eventsFrom_bounds rest _ _ _ _ _ v hv
          exact ⟨hb, fun hn => (hp hn).trans (resumeCaller_memoryPotential_le hn hs
            (by rw [← (_root_.Jaune.Frame.run_iff ..).mp ⟨child⟩]; exact .ran he) hr)⟩
  | callRanEnd hs he child hr =>
    rw [eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact ⟨rfl, fun _ => Nat.le_refl _⟩
    · have hctx := step_spawn_enter_context hs he
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨hb, hp⟩ := eventsFrom_bounds child _ _ _ _ _ v hv
        refine ⟨hb.trans hctx.1, fun hn => ?_⟩
        have hgrant := (step_spawn_potential hs hn).1
        have hc := hp (by rw [hctx.1]; exact hn)
        rw [enter_run_memoryPotential he] at hc
        omega
      · simp at hv
termination_by sizeOf t

private theorem eventsFrom_calldata {r out} (t : Frame.Run r (.exit out))
    (path kept frameStart enclosing counter) (hn : r.context.block.rules.stateGas = none)
    (hpot : Machine.memoryPotential r.state.machine < 2 ^ 63)
    (hdata : r.context.calldata.length < 2 ^ 63) :
    ∀ v, Event.visit v ∈ eventsFrom t path kept frameStart enclosing counter →
      v.node.start.context.calldata.length < 2 ^ 63 := by
  intro v hv
  cases t with
  | halt =>
    simp only [eventsFrom, List.mem_singleton, Event.visit.injEq] at hv
    subst hv; exact hdata
  | callDoneEnd =>
    simp only [eventsFrom, List.mem_singleton, Event.visit.injEq] at hv
    subst hv; exact hdata
  | next hs rest =>
    rw [eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact hdata
    · exact eventsFrom_calldata rest _ _ _ _ _ hn
        ((step_memory_accounting_output r hn hs).trans_lt hpot) hdata v hv
  | callDone hs he hr rest =>
    rw [eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact hdata
    · exact eventsFrom_calldata rest _ _ _ _ _ hn
        ((resumeCaller_memoryPotential_le hn hs (.done he) hr).trans_lt hpot) hdata v hv
  | callRan hs he child hr rest =>
    rw [eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact hdata
    · have hctx := step_spawn_enter_context hs he
      have hgrant := (step_spawn_potential hs hn).1
      rcases List.mem_append.mp hv with hv | hv
      · refine eventsFrom_calldata child _ _ _ _ _ (by rw [hctx.1]; exact hn) ?_ ?_ v hv
        · rw [enter_run_memoryPotential he]; omega
        · rw [Frame.enter_run_context he]; exact step_spawn_calldata_length_lt_two_pow_63 hs hn hpot
      · rcases List.mem_cons.mp hv with hv | hv
        · cases hv
        · exact eventsFrom_calldata rest _ _ _ _ _ hn
            ((resumeCaller_memoryPotential_le hn hs
              (by rw [← (_root_.Jaune.Frame.run_iff ..).mp ⟨child⟩]; exact .ran he) hr).trans_lt hpot) hdata v hv
  | callRanEnd hs he child hr =>
    rw [eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact hdata
    · have hctx := step_spawn_enter_context hs he
      have hgrant := (step_spawn_potential hs hn).1
      rcases List.mem_append.mp hv with hv | hv
      · refine eventsFrom_calldata child _ _ _ _ _ (by rw [hctx.1]; exact hn) ?_ ?_ v hv
        · rw [enter_run_memoryPotential he]; omega
        · rw [Frame.enter_run_context he]; exact step_spawn_calldata_length_lt_two_pow_63 hs hn hpot
      · simp at hv
termination_by sizeOf t

private theorem visit_event {r out} {t : Frame.Run r (.exit out)} {v : Visit} (hv : v ∈ visits t) :
    Event.visit v ∈ events t := by
  obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp hv
  cases e with
  | exit _ => cases hx
  | visit w => cases hx; exact he

/-- Every visit of a run runs under the root's block context: children inherit it. -/
theorem visits_block {r out} (t : Frame.Run r (.exit out)) {v : Visit} (hv : v ∈ visits t) :
    v.node.start.context.block = r.context.block :=
  (eventsFrom_bounds t _ _ _ _ _ v (visit_event hv)).1

/-- Every visit of a run, on a fork without state gas, keeps its memory potential within the
root's: a child's grant and its caller's checkpoint share the caller's potential, and the
caller resumes with at most the child's unspent gas. -/
theorem visits_memoryPotential_le {r out} (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none) {v : Visit} (hv : v ∈ visits t) :
    Machine.memoryPotential v.node.start.state.machine ≤ Machine.memoryPotential r.state.machine :=
  (eventsFrom_bounds t _ _ _ _ _ v (visit_event hv)).2 hn

/-- Every visit of a run whose root is entered with calldata shorter than `2 ^ 63` bytes, on a
fork without state gas, has calldata shorter than `2 ^ 63` bytes. -/
theorem visits_calldata_length_lt_two_pow_63 {r out} (t : Frame.Run r (.exit out)) (root : r.Entered)
    (hn : r.context.block.rules.stateGas = none) (hdata : r.context.calldata.length < 2 ^ 63)
    {v : Visit} (hv : v ∈ visits t) : v.node.start.context.calldata.length < 2 ^ 63 :=
  eventsFrom_calldata t _ _ _ _ _ hn (entered_memoryPotential_lt root) hdata v (visit_event hv)

/-- Every frame of such a run has calldata shorter than `2 ^ 63` bytes. -/
theorem frames_calldata_length_lt_two_pow_63 {r out} (t : Frame.Run r (.exit out)) (root : r.Entered)
    (hn : r.context.block.rules.stateGas = none) (hdata : r.context.calldata.length < 2 ^ 63)
    {n : Node} (hn' : n ∈ frames t) : n.start.context.calldata.length < 2 ^ 63 := by
  simp only [frames, List.mem_map, List.mem_filter] at hn'
  obtain ⟨v, ⟨hv, _⟩, rfl⟩ := hn'
  exact visits_calldata_length_lt_two_pow_63 t root hn hdata hv

/-- Along one frame whose start has memory potential below `2 ^ 63`, on a fork without state
gas, every result a child hands back has an output shorter than `2 ^ 63` bytes. -/
theorem spine_childResult_output_length_lt_two_pow_63 {r out} (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none)
    (hpot : Machine.memoryPotential r.state.machine < 2 ^ 63) {x : Node} (hx : x ∈ spine t)
    {res : Frame.Result} (hr : x.head.childResult? = some (.ok res)) : res.output.length < 2 ^ 63 := by
  cases t with
  | halt hs =>
    simp only [spine, List.mem_singleton] at hx; subst hx
    simp [Node.head, Head.childResult?] at hr
  | callDoneEnd hs he hres =>
    simp only [spine, List.mem_singleton] at hx; subst hx
    simp only [Node.head, Head.childResult?, Option.some.injEq] at hr
    exact step_spawn_result_output_length_lt_two_pow_63 hs hn hpot (by rw [← hr]; exact .done he)
  | callRanEnd hs he child hres =>
    simp only [spine, List.mem_singleton] at hx; subst hx
    simp only [Node.head, Head.childResult?, Option.some.injEq] at hr
    exact step_spawn_result_output_length_lt_two_pow_63 hs hn hpot
      (by rw [← hr, ← (_root_.Jaune.Frame.run_iff ..).mp ⟨child⟩]; exact .ran he)
  | next hs rest =>
    rw [spine] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [Node.head, Head.childResult?] at hr
    · exact spine_childResult_output_length_lt_two_pow_63 rest hn
        ((step_memory_accounting_output r hn hs).trans_lt hpot) hx hr
  | callDone hs he hres rest =>
    rw [spine] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [Node.head, Head.childResult?, Option.some.injEq] at hr
      exact step_spawn_result_output_length_lt_two_pow_63 hs hn hpot (by rw [← hr]; exact .done he)
    · exact spine_childResult_output_length_lt_two_pow_63 rest hn
        ((resumeCaller_memoryPotential_le hn hs (.done he) hres).trans_lt hpot) hx hr
  | callRan hs he child hres rest =>
    rw [spine] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [Node.head, Head.childResult?, Option.some.injEq] at hr
      exact step_spawn_result_output_length_lt_two_pow_63 hs hn hpot
        (by rw [← hr, ← (_root_.Jaune.Frame.run_iff ..).mp ⟨child⟩]; exact .ran he)
    · exact spine_childResult_output_length_lt_two_pow_63 rest hn
        ((resumeCaller_memoryPotential_le hn hs
          (by rw [← (_root_.Jaune.Frame.run_iff ..).mp ⟨child⟩]; exact .ran he) hres).trans_lt hpot) hx hr
termination_by sizeOf t

/-- In a run whose root is entered, on a fork without state gas, every result a child hands back
along any visited frame's spine has an output shorter than `2 ^ 63` bytes. -/
theorem visits_spine_childResult_output_length_lt_two_pow_63 {r out} (t : Frame.Run r (.exit out))
    (root : r.Entered) (hn : r.context.block.rules.stateGas = none) {v : Visit} (hv : v ∈ visits t)
    {x : Node} (hx : x ∈ spine v.node.run) {res : Frame.Result}
    (hr : x.head.childResult? = some (.ok res)) : res.output.length < 2 ^ 63 :=
  spine_childResult_output_length_lt_two_pow_63 v.node.run (by rw [visits_block t hv]; exact hn)
    ((visits_memoryPotential_le t hn hv).trans_lt (entered_memoryPotential_lt root)) hx hr

/-- In a run whose root is entered, on a fork without state gas, every call's result has an
output shorter than `2 ^ 63` bytes. -/
theorem calls_result_output_length_lt_two_pow_63 {r out} (t : Frame.Run r (.exit out))
    (root : r.Entered) (hn : r.context.block.rules.stateGas = none) {c : Call} (hc : c ∈ calls t)
    {res : Frame.Result} (hr : c.result = .ok res) : res.output.length < 2 ^ 63 := by
  obtain ⟨_, _, hs⟩ := calls_step_spawn hc
  have hsite := calls_site_mem hc
  exact step_spawn_result_output_length_lt_two_pow_63 hs (by rw [visits_block t hsite]; exact hn)
    ((visits_memoryPotential_le t hn hsite).trans_lt (entered_memoryPotential_lt root))
    (by rw [← hr]; exact calls_childResult hc)

end Frame.Run

/-! ### Top-level frames -/

/-- The root a fresh top-level input enters runs on the input's calldata. -/
theorem TopLevel.run_root_calldata {input : TopLevel.Input} {result : TopLevel.Result} {root : Root}
    (hi : input.Fresh) (accepted : TopLevel.run input = .ok result)
    (entry : result.enteredRoot = some root) :
    root.running.context.calldata = input.message.context.calldata := by
  unfold TopLevel.run at accepted
  obtain ⟨prepared, hp, accepted⟩ := Except.bind_eq_ok accepted
  cases prepared with
  | refused reason => cases accepted; cases entry
  | frame message checkpoint refund =>
    obtain ⟨hdata, _⟩ := TopLevel.prepare_fresh hi.1 hp
    simp only [TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at accepted
    cases htop : Frame.runTopWithRoot ⟨message, checkpoint⟩ with
    | error e => rw [htop] at accepted; cases accepted
    | ok top =>
      rw [htop] at accepted
      cases accepted
      have hroot := Frame.runTopWithRoot_root htop
      cases hr : top.root with
      | none => simp [TopLevel.Result.enteredRoot, hr] at entry
      | some running =>
        simp only [TopLevel.Result.enteredRoot, hr, Option.map_some, Option.some.injEq] at entry
        subst entry
        rw [hr] at hroot
        cases he : enterWith ⟨message, checkpoint⟩ (Frame.mk message checkpoint).checkpoint with
        | done => rw [he] at hroot; cases hroot
        | run r =>
          rw [he] at hroot
          cases hroot
          obtain ⟨_, hctx, _⟩ := Frame.enterWith_run he
          show running.context.calldata = _
          rw [hctx]
          exact hdata

private theorem Transaction.prepare_calldata_length_le {block : BlockContext} {state : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (h : Transaction.prepare block state admitted tx = .ok prepared) :
    prepared.input.message.context.calldata.length ≤ tx.data.length := by
  unfold Transaction.prepare at h
  obtain ⟨st, _, h⟩ := Except.bind_eq_ok h
  cases h
  dsimp only
  split <;> simp_all

/-- The root of a transaction a block with a valid gas limit runs has calldata no longer than
the transaction's gas limit, below `2 ^ 63`. -/
theorem Transaction.run_root_calldata_length_lt {block : BlockContext} {state : State}
    {bout : BlockOutput} {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result}
    {output : BlockOutput} {root : Root} (gasLimit : block.gasLimit < 2 ^ 63)
    (accepted : Transaction.run block state bout tx index = .ok (run, output))
    (entry : run.message.enteredRoot = some root) :
    root.running.context.calldata.length ≤ tx.gasLimit ∧ root.running.context.calldata.length < 2 ^ 63 := by
  have roots := Transaction.run_messageRoots accepted
  unfold Transaction.run at accepted
  obtain ⟨admitted, ha, accepted⟩ := Except.bind_eq_ok accepted
  obtain ⟨prepared, hp, accepted⟩ := Except.bind_eq_ok accepted
  obtain ⟨message, _, settled⟩ := Except.bind_eq_ok accepted
  have hentry : run.entry = prepared.input := by
    unfold Transaction.settle at settled
    obtain ⟨_, _, settled⟩ := Except.bind_eq_ok settled
    cases settled
    rfl
  obtain ⟨hd, hg⟩ := Transaction.admit_bounds ha
  have hfresh := Transaction.prepare_fresh hp (by omega) (by omega)
  have hlen := Transaction.prepare_calldata_length_le hp
  rw [← hentry] at hfresh hlen
  rw [TopLevel.run_root_calldata hfresh roots.1 entry]
  constructor <;> omega

private theorem SystemCall.run_root_calldata {block : BlockContext} {state : State} {target : Address}
    {code : ByteArray} {data : Bytes} {run : SystemCall.Result} {root : Root} (hdata : data.length < 2 ^ 63)
    (accepted : SystemCall.run block state target code data = .ok run)
    (entry : run.message.enteredRoot = some root) : root.running.context.calldata.length < 2 ^ 63 := by
  unfold SystemCall.run at accepted
  obtain ⟨message, hm, accepted⟩ := Except.bind_eq_ok accepted
  obtain ⟨_, _, accepted⟩ := Except.bind_eq_ok accepted
  cases accepted
  rw [TopLevel.run_root_calldata (TopLevel.systemInput_fresh (by omega)) hm entry]
  exact hdata

/-- A system call operation's calldata, when it has one, is shorter than `2 ^ 63` bytes. -/
private def ShortData : BodyOperation → Prop
  | .systemCall _ data _ => ∀ d, data = .ok d → d.length < 2 ^ 63
  | _ => True

private theorem Body.stepRecorded_root_calldata {block : BlockContext} {p : Jaune.Body.Prefix} {op : BodyOperation}
    {record : Body.OperationResult} {next : Jaune.Body.Prefix} {root : Root} (gasLimit : block.gasLimit < 2 ^ 63)
    (hop : ShortData op) (h : Body.stepRecorded block p op = .ok (record, next))
    (entry : record.enteredRoot = some root) : root.running.context.calldata.length < 2 ^ 63 := by
  cases op with
  | systemCall address data index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨d, hd, h⟩ := Except.bind_eq_ok h
    obtain ⟨message, hm, h⟩ := Except.bind_eq_ok h
    cases h
    exact SystemCall.run_root_calldata (hop d hd) (Except.mapError_eq_ok_iff.mp hm) entry
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hr, h⟩ := Except.bind_eq_ok h
    cases h
    exact (Transaction.run_root_calldata_length_lt gasLimit hr entry).2
  | requestCall type address index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨message, hm, h⟩ := Except.bind_eq_ok h
    cases h
    unfold SystemCall.runChecked at hm
    dsimp only at hm
    split at hm
    · simp [bind, Except.bind] at hm
    · obtain ⟨checked, hr, hm⟩ := Except.bind_eq_ok hm
      have hrun : checked = message := by split at hm <;> cases hm; rfl
      subst hrun
      exact SystemCall.run_root_calldata (by simp) (Except.mapError_eq_ok_iff.mp hr) entry
  | withdrawals ws index =>
    simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases entry
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; cases entry
  | rewards coinbase reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases entry
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases entry
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; cases entry

private theorem body_run_root_calldata {block : BlockContext} (gasLimit : block.gasLimit < 2 ^ 63) :
    ∀ (ops : List BodyOperation) {p : Jaune.Body.Prefix} {records : List Body.OperationResult} {final : Jaune.Body.Prefix},
      (∀ op ∈ ops, ShortData op) → Body.runRecorded block p ops = .ok (records, final) →
      ∀ record ∈ records, ∀ root, record.enteredRoot = some root →
        root.running.context.calldata.length < 2 ^ 63
  | [], _, _, _, _, h => by cases h; simp
  | op :: ops, p, records, final, hops, h => by
    simp only [Body.runRecorded] at h
    obtain ⟨⟨record, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨rest, final'⟩, hrest, h⟩ := Except.bind_eq_ok h
    cases h
    intro r hr root entry
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Body.stepRecorded_root_calldata gasLimit (hops op (List.mem_cons_self ..)) hstep entry
    · exact body_run_root_calldata gasLimit ops (fun o ho => hops o (List.mem_cons_of_mem _ ho)) hrest r hr root entry

private theorem shortData_of_not_systemCall {op : BodyOperation}
    (h : ∀ a d i, op ≠ .systemCall a d i) : ShortData op := by
  cases op with
  | systemCall a d i => exact absurd rfl (h a d i)
  | _ => trivial

private theorem operations_shortData (block : BlockContext) (txs : List Jaune.Transaction) (ommers : List Header)
    (wds : List Withdrawal) : ∀ op ∈ Body.operations block txs ommers wds, ShortData op := by
  intro op hop
  simp only [Body.operations, Body.postExecutionOperations, List.mem_append] at hop
  rcases hop with (hop | hop) | hop
  · simp only [Body.preExecutionOperations, List.mem_append] at hop
    rcases hop with hop | hop
    · split at hop
      · simp only [List.mem_singleton] at hop
        subst hop
        intro d hd
        cases hd
        simp [U256.length_toBytes]
      · simp at hop
    · split at hop
      · simp only [List.mem_singleton] at hop
        subst hop
        intro d hd
        cases hl : block.blockHashes.getLast? with
        | none => simp [hl, Option.toExcept, Except.map] at hd
        | some x =>
          simp only [hl, Option.toExcept, Except.map, Except.ok.injEq] at hd
          subst hd
          simp [U256.length_toBytes]
      · simp at hop
  · apply shortData_of_not_systemCall
    simp only [Jaune.Body.transactionOperations, List.mem_map] at hop
    obtain ⟨⟨i, tx⟩, _, rfl⟩ := hop
    intro a d j h
    cases h
  · apply shortData_of_not_systemCall
    intro a d j h
    subst h
    simp only [Body.withdrawalOperations, Body.requestOperations, Body.finalOperations, List.mem_append] at hop
    rcases hop with hop | hop | hop
    · split at hop <;> simp at hop
    · split at hop <;> simp at hop
    · split at hop <;> simp at hop

/-- Every top-level frame the run of a block with a valid gas limit enters has calldata shorter
than `2 ^ 63` bytes. -/
theorem Block.BodyRecord.roots_calldata_length_lt_two_pow_63 {fork : Fork} {parent : BlockChain}
    {block : Block} {run : Block.BodyRecord} (executed : Block.runBodyRecorded fork parent block = .ok run)
    (gasLimit : block.header.gasLimit < 2 ^ 63) :
    ∀ root ∈ run.roots, root.running.context.calldata.length < 2 ^ 63 := by
  unfold Block.runBodyRecorded at executed
  obtain ⟨decoded, _, executed⟩ := Except.bind_eq_ok executed
  obtain ⟨⟨ops, final⟩, hr, executed⟩ := Except.bind_eq_ok executed
  cases executed
  intro root hroot
  obtain ⟨record, hrec, entry⟩ := List.mem_filterMap.mp hroot
  exact body_run_root_calldata (block := initBlockContext fork parent block.header) gasLimit _
    (operations_shortData _ _ _ _) hr record hrec root entry

/-- Every top-level frame a kept history enters has calldata shorter than `2 ^ 63` bytes. -/
theorem IsHistory.roots_calldata_length_lt_two_pow_63 {cfg : ChainConfig} {start post : BlockChain}
    {blocks : List KeptBlock} (history : IsHistory cfg start blocks post) :
    ∀ block ∈ blocks, ∀ root ∈ block.run.roots, root.running.context.calldata.length < 2 ^ 63 := by
  induction history with
  | refl => simp
  | @step blocks last prior checked ih =>
    intro block hb
    rcases List.mem_append.mp hb with hb | hb
    · exact ih block hb
    · rw [List.mem_singleton.mp hb]
      exact Block.BodyRecord.roots_calldata_length_lt_two_pow_63 last.executed checked.gasLimit_lt

/-! ### Kept histories -/

/-- Every frame of every run a kept history makes, on a fork without state gas, has calldata
shorter than `2 ^ 63` bytes. -/
theorem IsHistory.frames_calldata_length_lt_two_pow_63 {cfg : ChainConfig} {start post : BlockChain}
    {blocks : List KeptBlock} (history : IsHistory cfg start blocks post) {block : KeptBlock}
    (hb : block ∈ blocks) {root : Root} (hr : root ∈ block.run.roots) {n : Frame.Run.Node}
    (hn : n ∈ root.run.frames) (hs : n.start.context.block.rules.stateGas = none) :
    n.start.context.calldata.length < 2 ^ 63 := by
  simp only [Frame.Run.frames, List.mem_map, List.mem_filter] at hn
  obtain ⟨v, ⟨hv, _⟩, rfl⟩ := hn
  exact Frame.Run.visits_calldata_length_lt_two_pow_63 root.run (history.roots_entered block hb root hr)
    (by rw [← Frame.Run.visits_block root.run hv]; exact hs)
    (history.roots_calldata_length_lt_two_pow_63 block hb root hr) hv

/-- Along every frame of every run a kept history makes, on a fork without state gas, every
result a child hands back has an output shorter than `2 ^ 63` bytes. -/
theorem IsHistory.frames_spine_childResult_output_length_lt_two_pow_63 {cfg : ChainConfig}
    {start post : BlockChain} {blocks : List KeptBlock} (history : IsHistory cfg start blocks post)
    {block : KeptBlock} (hb : block ∈ blocks) {root : Root} (hr : root ∈ block.run.roots)
    {n : Frame.Run.Node} (hn : n ∈ root.run.frames) (hs : n.start.context.block.rules.stateGas = none)
    {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine n.run) {res : Frame.Result}
    (hres : x.head.childResult? = some (.ok res)) : res.output.length < 2 ^ 63 := by
  simp only [Frame.Run.frames, List.mem_map, List.mem_filter] at hn
  obtain ⟨v, ⟨hv, _⟩, rfl⟩ := hn
  exact Frame.Run.visits_spine_childResult_output_length_lt_two_pow_63 root.run
    (history.roots_entered block hb root hr)
    (by rw [← Frame.Run.visits_block root.run hv]; exact hs) hv hx hres

/-- Every call a kept history makes, on a fork without state gas, hands back a result whose
output is shorter than `2 ^ 63` bytes. -/
theorem IsHistory.calls_result_output_length_lt_two_pow_63 {cfg : ChainConfig}
    {start post : BlockChain} {blocks : List KeptBlock} (history : IsHistory cfg start blocks post)
    {c : Frame.Run.Call} (hc : c ∈ IsHistory.calls blocks)
    (hs : c.site.node.start.context.block.rules.stateGas = none) {res : Frame.Result}
    (hres : c.result = .ok res) : res.output.length < 2 ^ 63 := by
  obtain ⟨block, hb, root, hr, hc⟩ := IsHistory.mem_calls.mp hc
  exact Frame.Run.calls_result_output_length_lt_two_pow_63 root.run
    (history.roots_entered block hb root hr)
    (by rw [← Frame.Run.visits_block root.run (Frame.Run.calls_site_mem hc)]; exact hs) hc hres

end Jaune
