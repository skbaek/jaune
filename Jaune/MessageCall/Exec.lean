import Jaune.MessageCall.Driver
import Jaune.Implementation.CachedDriver

/-!
# The total checked interpreter, and the top-level frame (goal `jaune-shape-and-names-v1`, G2b, F1d)

`Checked.exec` runs the driver with fuel seeded from the frame's own gas measure; the exhaustion
branch is a typed internal invariant fault. `Checked.Frame.runTop` enters a top-level frame from
its checkpoint, runs `exec` and settles.

It sits in its own module, as `Jaune.MessageCall.Exec` does for the `Devm` interpreter, so that
the cached twin of the driver, with its compiled-code substitution theorem, is imported here
before `exec` is compiled: that substitution rewrites only code compiled after it. The import of
`Jaune.Implementation.CheckedCachedDriver` carries an `implementation_imports` row in
`scripts/layering.json`, and the substitution attribute a row in `scripts/hygiene-allow.txt`;
`scripts/check-memory-probe.sh` fails without either.
-/

namespace Jaune

open Jaune

/-- The total interpreter over the driver `Checked.execFueled`. -/
def Frame.run (r : Frame.Running) : Except Fault Frame.Exit :=
  match (Frame.runFueled r (sufficientFuel r.state.machine.gasMeasure)).run with
  | some x => x
  | none => .error (.internal (.invariant .none))

/-- Run a top-level frame from its checkpoint, to its settled result. A frame that finishes on
entry, such as a precompile, is settled there. -/
def Frame.runTop (f : Frame) : Except Fault Frame.Result :=
  match enterWith f f.checkpoint with
  | .done result => result
  | .run r => Frame.run r >>= settle f

theorem Frame.runTop_eq (f : Frame) : f.runTop =
    match enterWith f f.checkpoint with
    | .done result => result
    | .run r => Frame.run r >>= settle f := rfl

namespace TopLevel

/-- A refusal before any frame was entered. State-gas forks keep the reads from
preparation and restore the reservoir to its message grant. -/
inductive Refusal where
  | collision (reason : ExceptionalHalt)
  | stateGas (reason : ExceptionalHalt) (stateGasLeft : Nat)
      (accountReads : AddressSet) (storageReads : KeySet)

inductive Preparation where
  | refused (reason : Refusal)
  | frame (frame : Frame) (authorizationRefund : Nat)

/-- A refusal has no frame. An executed frame has its settled result. -/
inductive Result where
  | refused (reason : Refusal)
  | frame (frame : Frame) (authorizationRefund : Nat) (result : Frame.Result)

/-- The settled frame's refund, plus the authorization refund on forks without state gas.
A successful frame with a negative refund counter faults. -/
def Result.refundCounter : Result → Except Fault Nat
  | .refused _ => .ok 0
  | .frame f authorizationRefund result =>
    let refund : Except Fault Nat := match result with
      | .success _ _ _ _ substate _ =>
        (Int.toNat? substate.refund).toExcept
          (Fault.internal (.invariant (.text "refund counter is negative")))
      | _ => .ok 0
    match f.message.context.block.rules.stateGas with
    | none => (authorizationRefund + ·) <$> refund
    | some _ => refund

def Preparation.run : Preparation → Except Fault Result
  | .refused reason => .ok (.refused reason)
  | .frame f refund => f.runTop.map (.frame f refund)

end TopLevel

end Jaune
