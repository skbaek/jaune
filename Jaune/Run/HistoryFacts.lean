import Jaune.Run.History
import Jaune.FrameRun.Sized

/-! # Frame and call facts for configured histories -/

namespace Jaune.History

/-- A history call belongs to one of its entered executions. -/
theorem mem_calls {hist : History} {c : Frame.Run.Call} :
    c ∈ hist.calls ↔ ∃ execution ∈ hist.executions, c ∈ execution.run.calls := by
  simp only [History.calls, History.executions, Block.BodyRecord.calls, TopLevel.Execution.calls, List.mem_flatMap]
  constructor
  · rintro ⟨block, hb, execution, hr, hc⟩
    exact ⟨execution, ⟨block, hb, hr⟩, hc⟩
  · rintro ⟨execution, ⟨block, hb, hr⟩, hc⟩
    exact ⟨block, hb, execution, hr, hc⟩

/-- Every top-level frame in the history has calldata shorter than `2 ^ 63` bytes. -/
theorem executions_calldata_length_lt_two_pow_63 (hist : History) {execution : TopLevel.Execution}
    (hr : execution ∈ hist.executions) : execution.running.context.calldata.length < 2 ^ 63 := by
  change execution ∈ hist.runs.flatMap (fun r => r.body.executions) at hr
  obtain ⟨block, _, hr⟩ := List.mem_flatMap.mp hr
  exact Block.BodyRecord.executions_calldata_length_lt_two_pow_63 block.run_eq block.gasLimit_lt execution hr

/-- On a fork without state gas, every entered frame has calldata shorter than `2 ^ 63` bytes. -/
theorem frames_calldata_length_lt_two_pow_63 (hist : History) {execution : TopLevel.Execution}
    (hr : execution ∈ hist.executions) {n : Frame.Run.Node} (hn : n ∈ execution.run.frames)
    (hs : n.start.context.block.rules.stateGas = none) :
    n.start.context.calldata.length < 2 ^ 63 := by
  simp only [Frame.Run.frames, List.mem_map, List.mem_filter] at hn
  obtain ⟨v, ⟨hv, _⟩, rfl⟩ := hn
  exact Frame.Run.visits_calldata_length_lt_two_pow_63 execution.run (hist.executions_run_entered execution hr).2
    (by rw [← Frame.Run.visits_block execution.run hv]; exact hs)
    (hist.executions_calldata_length_lt_two_pow_63 hr) hv

/-- On a fork without state gas, every child result on a frame's spine has output shorter
than `2 ^ 63` bytes. -/
theorem frames_spine_childResult_output_length_lt_two_pow_63 (hist : History) {execution : TopLevel.Execution}
    (hr : execution ∈ hist.executions) {n : Frame.Run.Node} (hn : n ∈ execution.run.frames)
    (hs : n.start.context.block.rules.stateGas = none) {x : Frame.Run.Node}
    (hx : x ∈ Frame.Run.spine n.run) {res : Frame.Result}
    (hres : x.head.childResult? = some (.ok res)) : res.output.length < 2 ^ 63 := by
  simp only [Frame.Run.frames, List.mem_map, List.mem_filter] at hn
  obtain ⟨v, ⟨hv, _⟩, rfl⟩ := hn
  exact Frame.Run.visits_spine_childResult_output_length_lt_two_pow_63 execution.run
    (hist.executions_run_entered execution hr).2
    (by rw [← Frame.Run.visits_block execution.run hv]; exact hs) hv hx hres

/-- On a fork without state gas, every call result has output shorter than `2 ^ 63` bytes. -/
theorem calls_result_output_length_lt_two_pow_63 (hist : History) {c : Frame.Run.Call}
    (hc : c ∈ hist.calls) (hs : c.site.node.start.context.block.rules.stateGas = none)
    {res : Frame.Result} (hres : c.result = .ok res) : res.output.length < 2 ^ 63 := by
  obtain ⟨execution, hr, hc⟩ := mem_calls.mp hc
  exact Frame.Run.calls_result_output_length_lt_two_pow_63 execution.run
    (hist.executions_run_entered execution hr).2
    (by rw [← Frame.Run.visits_block execution.run (Frame.Run.calls_site_mem hc)]; exact hs) hc hres

/-- Every call of the history that ran started its child from an entered state. -/
theorem calls_ran_entered (hist : History) {c : Frame.Run.Call} (hc : c ∈ hist.calls)
    {n : Frame.Run.Node} (hran : c.ran = some n) : n.start.Entered := by
  obtain ⟨execution, hr, hc⟩ := mem_calls.mp hc
  exact Frame.Run.calls_ran_entered execution.run (hist.executions_run_entered execution hr).2 hc hran

end Jaune.History
