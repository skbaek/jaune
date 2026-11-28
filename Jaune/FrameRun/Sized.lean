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

/-- A spawned child's calldata is no longer than the memory of the caller checkpoint it resumes:
a call's input window was expanded before the spawn, and a creation sends no calldata. -/
theorem step_spawn_calldata_length_le_memory_size {r : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} (h : step r = .ok (.spawn child p pc)) :
    child.message.context.calldata.length ≤ child.checkpoint.memory.size := by
  sorry

/-- A spawned child's calldata is shorter than `2 ^ 63` bytes when its caller's memory potential
is below `2 ^ 63`, on a fork without state gas. -/
theorem step_spawn_calldata_length_lt_two_pow_63 {r : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} (h : step r = .ok (.spawn child p pc)) (hn : r.context.block.rules.stateGas = none)
    (hpot : Machine.memoryPotential r.state.machine < 2 ^ 63) :
    child.message.context.calldata.length < 2 ^ 63 := by
  sorry

/-! ### Precompile outputs -/

/-- A precompile exit at entry has an output shorter than `2 ^ 63` bytes, given the message's
calldata and gas bounds. -/
theorem enter_native_ok_output_length_lt_two_pow_63 {f : Frame} {world : World} {adr : Address}
    {exit : Frame.Exit} (h : runPrecompile (Frame.entered f f.startState world) adr = .ok exit)
    (hdata : f.message.context.calldata.length < 2 ^ 63) (hgas : f.message.gas < 2 ^ 63) :
    exit.output.length < 2 ^ 63 := by
  sorry

/-! ### A child's result -/

/-- The result a call's child hands back, at entry or after its run, has an output shorter than
`2 ^ 63` bytes when the caller's memory potential is below `2 ^ 63`, on a fork without state gas.
This covers reverted outputs too. -/
theorem step_spawn_result_output_length_lt_two_pow_63 {r : Frame.Running} {child : Frame}
    {p : Pending} {pc : Nat} {res : Frame.Result} (h : step r = .ok (.spawn child p pc))
    (hn : r.context.block.rules.stateGas = none)
    (hpot : Machine.memoryPotential r.state.machine < 2 ^ 63)
    (hc : Frame.ChildResult child (.ok res)) : res.output.length < 2 ^ 63 := by
  sorry

namespace Frame.Run

/-- The result the first step of a run hands its caller from a child, when that step calls. -/
def Head.childResult? : Head → Option (Except Fault Frame.Result)
  | .callDone _ res _ _ | .callDoneEnd _ res _ => some res
  | .callRan f _ raw _ _ | .callRanEnd f _ raw _ => some (raw >>= settle f)
  | .halt _ | .next .. => none

/-! ### Over a run -/

/-- Every visit of a run runs under the root's block context: children inherit it. -/
theorem visits_block {r out} (t : Frame.Run r (.exit out)) {v : Visit} (hv : v ∈ visits t) :
    v.node.start.context.block = r.context.block := by
  sorry

/-- Every visit of a run, on a fork without state gas, keeps its memory potential within the
root's: a child's grant and its caller's checkpoint share the caller's potential, and the
caller resumes with at most the child's unspent gas. -/
theorem visits_memoryPotential_le {r out} (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none) {v : Visit} (hv : v ∈ visits t) :
    Machine.memoryPotential v.node.start.state.machine ≤ Machine.memoryPotential r.state.machine := by
  sorry

/-- Every visit of a run whose root is entered with calldata shorter than `2 ^ 63` bytes, on a
fork without state gas, has calldata shorter than `2 ^ 63` bytes. -/
theorem visits_calldata_length_lt_two_pow_63 {r out} (t : Frame.Run r (.exit out)) (root : r.Entered)
    (hn : r.context.block.rules.stateGas = none) (hdata : r.context.calldata.length < 2 ^ 63)
    {v : Visit} (hv : v ∈ visits t) : v.node.start.context.calldata.length < 2 ^ 63 := by
  sorry

/-- Every frame of such a run has calldata shorter than `2 ^ 63` bytes. -/
theorem frames_calldata_length_lt_two_pow_63 {r out} (t : Frame.Run r (.exit out)) (root : r.Entered)
    (hn : r.context.block.rules.stateGas = none) (hdata : r.context.calldata.length < 2 ^ 63)
    {n : Node} (hn' : n ∈ frames t) : n.start.context.calldata.length < 2 ^ 63 := by
  sorry

/-- Along one frame whose start has memory potential below `2 ^ 63`, on a fork without state
gas, every result a child hands back has an output shorter than `2 ^ 63` bytes. -/
theorem spine_childResult_output_length_lt_two_pow_63 {r out} (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none)
    (hpot : Machine.memoryPotential r.state.machine < 2 ^ 63) {x : Node} (hx : x ∈ spine t)
    {res : Frame.Result} (hr : x.head.childResult? = some (.ok res)) : res.output.length < 2 ^ 63 := by
  sorry

/-- In a run whose root is entered, on a fork without state gas, every result a child hands back
along any visited frame's spine has an output shorter than `2 ^ 63` bytes. -/
theorem visits_spine_childResult_output_length_lt_two_pow_63 {r out} (t : Frame.Run r (.exit out))
    (root : r.Entered) (hn : r.context.block.rules.stateGas = none) {v : Visit} (hv : v ∈ visits t)
    {x : Node} (hx : x ∈ spine v.node.run) {res : Frame.Result}
    (hr : x.head.childResult? = some (.ok res)) : res.output.length < 2 ^ 63 := by
  sorry

/-- In a run whose root is entered, on a fork without state gas, every call's result has an
output shorter than `2 ^ 63` bytes. -/
theorem calls_result_output_length_lt_two_pow_63 {r out} (t : Frame.Run r (.exit out))
    (root : r.Entered) (hn : r.context.block.rules.stateGas = none) {c : Call} (hc : c ∈ calls t)
    {res : Frame.Result} (hr : c.result = .ok res) : res.output.length < 2 ^ 63 := by
  sorry

end Frame.Run

/-! ### Top-level frames -/

/-- The root a fresh top-level input enters runs on the input's calldata. -/
theorem TopLevel.run_root_calldata {input : TopLevel.Input} {result : TopLevel.Run} {root : Root}
    (hi : input.Fresh) (accepted : TopLevel.run input = .ok result)
    (entry : result.enteredRoot = some root) :
    root.running.context.calldata = input.message.context.calldata := by
  sorry

/-- The root of a transaction a block with a valid gas limit runs has calldata no longer than
the transaction's gas limit, below `2 ^ 63`. -/
theorem Transaction.run_root_calldata_length_lt {block : BlockContext} {state : State}
    {bout : BlockOutput} {tx : Jaune.Transaction} {index : Nat} {run : TransactionRun}
    {output : BlockOutput} {root : Root} (gasLimit : block.gasLimit < 2 ^ 63)
    (accepted : Transaction.run block state bout tx index = .ok (run, output))
    (entry : run.message.enteredRoot = some root) :
    root.running.context.calldata.length ≤ tx.gasLimit ∧ root.running.context.calldata.length < 2 ^ 63 := by
  sorry

/-- Every top-level frame the run of a block with a valid gas limit enters has calldata shorter
than `2 ^ 63` bytes. -/
theorem BlockRun.roots_calldata_length_lt_two_pow_63 {fork : Fork} {parent : BlockChain}
    {block : Block} {run : BlockRun} (executed : BlockRun.run fork parent block = .ok run)
    (gasLimit : block.header.gasLimit < 2 ^ 63) :
    ∀ root ∈ run.roots, root.running.context.calldata.length < 2 ^ 63 := by
  sorry

/-- Every top-level frame a kept history enters has calldata shorter than `2 ^ 63` bytes. -/
theorem KeptHistory.roots_calldata_length_lt_two_pow_63 {cfg : ChainConfig} {start post : BlockChain}
    {blocks : List KeptBlock} (history : KeptHistory cfg start blocks post) :
    ∀ block ∈ blocks, ∀ root ∈ block.run.roots, root.running.context.calldata.length < 2 ^ 63 := by
  sorry

/-! ### Kept histories -/

/-- Every frame of every run a kept history makes, on a fork without state gas, has calldata
shorter than `2 ^ 63` bytes. -/
theorem KeptHistory.frames_calldata_length_lt_two_pow_63 {cfg : ChainConfig} {start post : BlockChain}
    {blocks : List KeptBlock} (history : KeptHistory cfg start blocks post) {block : KeptBlock}
    (hb : block ∈ blocks) {root : Root} (hr : root ∈ block.run.roots) {n : Frame.Run.Node}
    (hn : n ∈ root.run.frames) (hs : n.start.context.block.rules.stateGas = none) :
    n.start.context.calldata.length < 2 ^ 63 := by
  sorry

/-- Along every frame of every run a kept history makes, on a fork without state gas, every
result a child hands back has an output shorter than `2 ^ 63` bytes. -/
theorem KeptHistory.frames_spine_childResult_output_length_lt_two_pow_63 {cfg : ChainConfig}
    {start post : BlockChain} {blocks : List KeptBlock} (history : KeptHistory cfg start blocks post)
    {block : KeptBlock} (hb : block ∈ blocks) {root : Root} (hr : root ∈ block.run.roots)
    {n : Frame.Run.Node} (hn : n ∈ root.run.frames) (hs : n.start.context.block.rules.stateGas = none)
    {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine n.run) {res : Frame.Result}
    (hres : x.head.childResult? = some (.ok res)) : res.output.length < 2 ^ 63 := by
  sorry

/-- Every call a kept history makes, on a fork without state gas, hands back a result whose
output is shorter than `2 ^ 63` bytes. -/
theorem KeptHistory.calls_result_output_length_lt_two_pow_63 {cfg : ChainConfig}
    {start post : BlockChain} {blocks : List KeptBlock} (history : KeptHistory cfg start blocks post)
    {c : Frame.Run.Call} (hc : c ∈ KeptHistory.calls blocks)
    (hs : c.site.node.start.context.block.rules.stateGas = none) {res : Frame.Result}
    (hres : c.result = .ok res) : res.output.length < 2 ^ 63 := by
  sorry

end Jaune
