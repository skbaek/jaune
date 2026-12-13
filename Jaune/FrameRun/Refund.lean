import Jaune.FrameRun.Entered
import Jaune.MessageCall.ResumeFacts
import Jaune.Instructions.StoreFacts
import Jaune.AccountWriteFacts

/-!
# The refund counter of a successful frame is non-negative

A frame's refund counter can go below zero: `SSTORE` takes back a clear refund when a slot it
cleared earlier in the transaction is written non-zero again, and that clear may have been paid to
a caller's counter. This module proves that the counter, together with the refund its callers
hold, never goes below what the cleared slots still owe.

The invariant `Invariant b L r` of a running frame `r`, for an offset `b` (the refund held by its
callers) and a list `L` of slots: `L` covers every slot of an older account with code that was
non-zero at the transaction's start and is zero now (`Cover`), the counter with its offset pays
`sstoreClearsSchedule` for each (`R * |L| ≤ b + refund`), and the recipient can still run code
whenever the frame has code (`Live`). Every step keeps it (`next_invariant`); a step that is not
`SSTORE` moves steadily (`Steady`: no refund lowered, no created account forgotten, no older live
account's storage changed or code lost). A spawned child starts with offset `b + checkpoint
refund` (`enter_run_invariant`), settles into a `ResultPost` (`settle_post`), and its caller
resumes with the invariant restored (`resume_invariant`); a reverted or halted child leaves the
caller's storage as it was. `run_post` closes the induction over `Frame.Run`.

With offset zero and no cleared slot at entry, a successful run ends with a non-negative counter
(`run_refund_nonnegative`), and a successful top-level frame settles with a non-negative refund
(`runTop_refund_nonnegative`), so `TopLevel.Result.refundCounter` does not fault
(`refundCounter_ok`).
-/

namespace Jaune

open Jaune

namespace Refund

/-! ### The invariant -/

/-- `a` can still run code in the world `w` with created accounts `C`: it was created in this
transaction, or it has code. Only such an account can be a running frame's recipient, so only
its storage can be written by `SSTORE`. -/
def Live (w : State) (C : AddressSet) (a : Address) : Prop :=
  a ∈ C ∨ (w.get a).code.size ≠ 0

/-- From `w` to `w'`, no account outside the created accounts `C'` loses its code, and an account
outside `C'` with code in `w'` had code in `w` and kept its storage. -/
def Frozen (C' : AddressSet) (w w' : State) : Prop :=
  ∀ a, a ∉ C' → ((w.get a).code.size ≠ 0 → (w'.get a).code.size ≠ 0) ∧
    ((w'.get a).code.size ≠ 0 → (w.get a).code.size ≠ 0 ∧ (w'.get a).storage = (w.get a).storage)

/-- A transition that writes no storage of a live, older account and lowers no refund. -/
def Steady (s s' : Frame.State) : Prop :=
  s.refund ≤ s'.refund ∧ (∀ a, a ∈ s.createdAccounts → a ∈ s'.createdAccounts) ∧
    Frozen s'.createdAccounts s.state s'.state

/-- `L` lists every slot whose clear refund the counter may still have to give back: a slot of an
older account with code that was non-zero when the transaction started (in `o`) and is zero now. -/
def Cover (o w : State) (C : AddressSet) (L : List (Address × U256)) : Prop :=
  ∀ a k, a ∉ C → (w.get a).code.size ≠ 0 → (o.get a).storage.get k ≠ 0 →
    (w.get a).storage.get k = 0 → (a, k) ∈ L

/-- The invariant of a running frame, for an offset `b` (the refund the frame's callers hold) and
a list `L` of slots: `L` covers the cleared slots, the counter (with its offset) pays a clear
refund for each, and the recipient is live whenever the frame has code. -/
structure Invariant (b : Int) (L : List (Address × U256)) (r : Frame.Running) : Prop where
  cover : Cover r.context.tx.originalState r.state.state r.state.createdAccounts L
  budget : (r.context.block.rules.gas.sstoreClearsSchedule : Int) * L.length ≤ b + r.state.refund
  live : r.context.code.size = 0 ∨ Live r.state.state r.state.createdAccounts r.context.recipient

/-! ### Laws of the relations -/

theorem Frozen.refl (C : AddressSet) (w : State) : Frozen C w w :=
  fun _ _ => ⟨id, fun h => ⟨h, rfl⟩⟩

theorem Frozen.trans {C C' : AddressSet} {w₁ w₂ w₃ : State}
    (sub : ∀ a, a ∈ C → a ∈ C') (h₁ : Frozen C w₁ w₂) (h₂ : Frozen C' w₂ w₃) : Frozen C' w₁ w₃ := by
  intro a ha
  have ha' : a ∉ C := fun h => ha (sub a h)
  refine ⟨fun hc => (h₂ a ha).1 ((h₁ a ha').1 hc), fun hc => ?_⟩
  obtain ⟨hc₂, hs₂⟩ := (h₂ a ha).2 hc
  obtain ⟨hc₁, hs₁⟩ := (h₁ a ha').2 hc₂
  exact ⟨hc₁, hs₂.trans hs₁⟩

theorem Frozen.mono {C C' : AddressSet} {w w' : State} (sub : ∀ a, a ∈ C → a ∈ C')
    (h : Frozen C w w') : Frozen C' w w' :=
  fun a ha => h a (fun h' => ha (sub a h'))

theorem Steady.refl (s : Frame.State) : Steady s s :=
  ⟨le_refl _, fun _ h => h, Frozen.refl _ _⟩

theorem Steady.trans {s₁ s₂ s₃ : Frame.State} (h₁ : Steady s₁ s₂) (h₂ : Steady s₂ s₃) : Steady s₁ s₃ :=
  ⟨le_trans h₁.1 h₂.1, fun a h => h₂.2.1 a (h₁.2.1 a h), Frozen.trans h₂.2.1 h₁.2.2 h₂.2.2⟩

theorem Live.of_frozen {C C' : AddressSet} {w w' : State} {a : Address}
    (sub : ∀ a, a ∈ C → a ∈ C') (hf : Frozen C' w w') (h : Live w C a) : Live w' C' a := by
  by_cases ha : a ∈ C'
  · exact .inl ha
  · rcases h with h | h
    · exact .inl (sub a h)
    · exact .inr ((hf a ha).1 h)

theorem Live.of_steady {s s' : Frame.State} {a : Address} (h : Steady s s')
    (hl : Live s.state s.createdAccounts a) : Live s'.state s'.createdAccounts a :=
  Live.of_frozen h.2.1 h.2.2 hl

theorem Cover.of_frozen {o w w' : State} {C C' : AddressSet} {L : List (Address × U256)}
    (sub : ∀ a, a ∈ C → a ∈ C') (hf : Frozen C' w w') (h : Cover o w C L) : Cover o w' C' L := by
  intro a k ha hc ho hz
  obtain ⟨hc', hs⟩ := (hf a ha).2 hc
  exact h a k (fun h' => ha (sub a h')) hc' ho (by rw [← hs]; exact hz)

theorem Cover.mono_created {o w : State} {C C' : AddressSet} {L : List (Address × U256)}
    (sub : ∀ a, a ∈ C → a ∈ C') (h : Cover o w C L) : Cover o w C' L :=
  Cover.of_frozen sub (Frozen.refl _ _) h

/-! ### Account writes -/

theorem get_writeAccount_self (w : State) (rule : EmptyRule) (a : Address)
    (f : Account → Account) :
    (w.writeAccount rule a f).get a = f (w.get a) ∨
      ((w.writeAccount rule a f).get a = .nil ∧ (f (w.get a)).code.size = 0) := by
  have er : State.get (w.erase a) a = .nil := by simp [State.get]
  have ins : State.get (w.insert a (f (w.get a))) a = f (w.get a) := by
    simp [State.get]
  cases rule <;> simp only [State.writeAccount] <;> split_ifs with herase
  all_goals first
    | exact .inl ins
    | refine .inr ⟨er, ?_⟩
  all_goals try simp only [decide_eq_true_eq, Bool.and_eq_true] at herase
  all_goals first | exact herase.1 | (rw [herase]; rfl) | (rw [herase.2]; rfl) | contradiction

theorem get_writeAccount_ne (w : State) (rule : EmptyRule) {a b : Address} (h : a ≠ b)
    (f : Account → Account) : (w.writeAccount rule a f).get b = w.get b := by
  have er : State.get (w.erase a) b = w.get b := by simp [State.get, Std.TreeMap.getD_erase, h]
  have ins : ∀ x, State.get (w.insert a x) b = w.get b := by
    intro x; simp [State.get, Std.TreeMap.getD_insert, h]
  cases rule <;> simp only [State.writeAccount] <;> split_ifs <;> first | exact er | exact ins _

/-- An account write that keeps the account's code and storage freezes every account. -/
theorem frozen_writeAccount (C : AddressSet) (w : State) (rule : EmptyRule) (a : Address)
    (f : Account → Account) (hc : (f (w.get a)).code = (w.get a).code)
    (hs : (f (w.get a)).storage = (w.get a).storage) : Frozen C w (w.writeAccount rule a f) := by
  intro b _
  by_cases hab : a = b
  · subst hab
    rcases get_writeAccount_self w rule a f with h | ⟨h, hz⟩
    · rw [h, hc, hs]; exact ⟨id, fun h => ⟨h, rfl⟩⟩
    · rw [h]
      refine ⟨fun h' => absurd (hc ▸ hz) h', fun h' => absurd ?_ h'⟩
      rfl
  · rw [get_writeAccount_ne w rule hab]
    exact ⟨id, fun h => ⟨h, rfl⟩⟩

/-! ### Steady transitions -/

theorem Steady.of_eq {s t : Frame.State} (hr : t.refund = s.refund)
    (hc : t.createdAccounts = s.createdAccounts) (hs : t.state = s.state) : Steady s t :=
  ⟨hr.ge, fun _ h => hc ▸ h, hs ▸ Frozen.refl _ _⟩

theorem Steady.of_write {s t : Frame.State} {rule : EmptyRule} {a : Address}
    {f : Account → Account} (hr : s.refund ≤ t.refund) (hc : t.createdAccounts = s.createdAccounts)
    (hs : t.state = s.state.writeAccount rule a f) (hcode : (f (s.state.get a)).code = (s.state.get a).code)
    (hstor : (f (s.state.get a)).storage = (s.state.get a).storage) : Steady s t :=
  ⟨hr, fun _ h => hc ▸ h, hs ▸ frozen_writeAccount _ _ _ _ _ hcode hstor⟩

theorem Steady.incrementNonce (s : Frame.State) (a : Address) : Steady s (s.incrementNonce a) :=
  Steady.of_write (rule := .erase) (a := a) (f := fun ac => {ac with nonce := ac.nonce + 1})
    (le_refl _) rfl rfl rfl rfl

theorem Steady.setBalance (s : Frame.State) (a : Address) (v : U256) : Steady s (s.setBalance a v) :=
  Steady.of_write (rule := .erase) (a := a) (f := fun ac => ac.withBalance v) (le_refl _) rfl rfl rfl rfl

theorem Steady.addBalance (s : Frame.State) (a : Address) (v : U256) : Steady s (s.addBalance a v) :=
  Steady.of_write (rule := .erase) (a := a) (f := fun ac => ac.withBalance _) (le_refl _) rfl rfl rfl rfl

theorem Steady.subtractBalance {s t : Frame.State} {a : Address} {v : U256}
    (h : s.subtractBalance a v = some t) : Steady s t := by
  simp only [Frame.State.subtractBalance, World.subtractBalance, State.subtractBalance] at h
  split_ifs at h
  · simp at h
  · simp only [bind, Option.bind, Option.map_some, Option.some.injEq] at h
    subst h
    exact Steady.of_write (rule := .erase) (a := a) (f := fun ac => ac.withBalance _) (le_refl _)
      rfl rfl rfl rfl

theorem Steady.creditBeneficiary (rules : ForkRules) (s : Frame.State) (a : Address) (v : U256) :
    Steady s (s.creditBeneficiary rules a v) := by
  unfold Frame.State.creditBeneficiary
  split
  · exact Steady.addBalance s a v
  · exact Steady.of_write (rule := .keep) (a := a) (f := fun ac => ac.withBalance _) (le_refl _)
      rfl rfl rfl rfl

theorem Steady.emitTransferLog (s : Frame.State) (a b : Address) (v : U256) :
    Steady s (s.emitTransferLog a b v) := by
  unfold Frame.State.emitTransferLog
  split <;> exact Steady.of_eq rfl rfl rfl

theorem Steady.creditSelfdestructRefund (rules : ForkRules) (p : Prop) [Decidable p]
    (s : Frame.State) : Steady s (s.creditSelfdestructRefund rules p) := by
  unfold Frame.State.creditSelfdestructRefund
  split
  · exact Steady.refl s
  · exact ⟨by simp [Frame.State.refund, Frame.State.withRefund, Frame.State.withSubstate],
      fun _ h => h, Frozen.refl _ _⟩

theorem Steady.of_nonce {s t : Frame.State} {a : Address} (hr : t.refund = s.refund)
    (hc : t.createdAccounts = s.createdAccounts) (hs : t.state = State.incrementNonce s.state a) :
    Steady s t :=
  Steady.of_write (rule := .erase) (a := a) (f := fun ac => {ac with nonce := ac.nonce + 1})
    hr.ge hc hs rfl rfl

/-! ### Message instructions -/

theorem code_size_of_delegated {code : ByteArray} {a : Address}
    (h : getDelegatedCodeAddress code = some a) : code.size ≠ 0 := by
  unfold getDelegatedCodeAddress at h
  split at h
  · rename_i hv
    rw [hv.1]; decide
  · cases h

theorem accessDelegation_state (rules : ForkRules) (t : Frame.State) (a : Address) :
    (ForkRules.accessDelegation rules t a).2.2.2.2.state = t.state ∧
      (ForkRules.accessDelegation rules t a).2.2.2.2.createdAccounts = t.createdAccounts ∧
      (ForkRules.accessDelegation rules t a).2.2.2.2.refund = t.refund := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- A call child's code, read through delegation, is empty unless its target has code. -/
theorem code_accessDelegation (rules : ForkRules) (t : Frame.State) (a : Address) :
    (ForkRules.accessDelegation rules t a).2.2.1.size = 0 ∨
      ((ForkRules.accessDelegation rules t a).2.2.2.2.state.get a).code.size ≠ 0 := by
  rw [(accessDelegation_state rules t a).1]
  unfold ForkRules.accessDelegation
  split
  · unfold GasSchedule.accessDelegation
    dsimp only
    split
    · rename_i hd; exact .inr (code_size_of_delegated hd)
    · by_cases h : (t.code a).size = 0
      · exact .inl h
      · exact .inr h
  · by_cases h : (t.code a).size = 0
    · exact .inl h
    · exact .inr h

/-- The Amsterdam form: the code read at the address `delegationCost` names. -/
theorem code_delegationCost (rules : ForkRules) (t u : Frame.State) (a : Address)
    (hu : u.state = t.state) :
    (completeDelegationAccess u (ForkRules.delegationCost rules t a).1
      (ForkRules.delegationCost rules t a).2.1).1.size = 0 ∨
      ((completeDelegationAccess u (ForkRules.delegationCost rules t a).1
        (ForkRules.delegationCost rules t a).2.1).2.state.get a).code.size ≠ 0 := by
  have hs : ∀ d x, (completeDelegationAccess u d x).2.state = t.state := by
    intro d x; cases d <;> exact hu
  rw [hs]
  unfold ForkRules.delegationCost completeDelegationAccess
  split
  · unfold GasSchedule.delegationCost
    split
    · rename_i hd; exact .inr (code_size_of_delegated hd)
    · dsimp only
      by_cases h : (t.code a).size = 0
      · exact .inl (by simpa [Frame.State.code, Frame.State.account, Frame.State.state, hu] using h)
      · exact .inr h
  · dsimp only
    by_cases h : (t.code a).size = 0
    · exact .inl (by simpa [Frame.State.code, Frame.State.account, Frame.State.state, hu] using h)
    · exact .inr h

/-- What a spawned child needs to start with a live recipient: it is a creation, it runs at its
caller's recipient, its code is empty, or its recipient is live at the checkpoint. -/
def SpawnLive (ctx : CallContext) (child : Frame) : Prop :=
  child.message.kind = .create ∨ child.message.context.recipient = ctx.recipient ∨
    child.message.context.code.size = 0 ∨
    Live child.checkpoint.state child.checkpoint.createdAccounts child.message.context.recipient

/-- A message instruction's outcome is steady from its start, and a spawned child's start is
live. -/
def MessagePost (ctx : CallContext) (s0 : Frame.State) : MessageOp.Outcome → Prop
  | .done (.ok t) => Steady s0 t
  | .done (.error (_, t)) => Steady s0 t
  | .spawn child _ => Steady s0 child.checkpoint ∧ SpawnLive ctx child

section walk

variable {ctx : CallContext} {s0 : Frame.State}

private abbrev MessageWalk (ctx : CallContext) (s0 : Frame.State)
    (x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome) : Prop :=
  Walk (Steady s0) (MessagePost ctx s0) x

private theorem post_ofExcept {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : MessageWalk ctx s0 x) : MessagePost ctx s0 (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error e => exact hx
  | ok o => exact hx

private theorem machineWalk_liftMachineValue {β : Type} {P : β → Prop} {α : Type} {s : Frame.State}
    {core : Machine → Except (ExceptionalHalt × Machine) (α × Machine)}
    {k : α × Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : Steady s0 s) (hk : ∀ a m, Walk (Steady s0) P (k (a, s.withMachine m))) :
    Walk (Steady s0) P (s.liftMachineValue core >>= k) := by
  unfold Frame.State.liftMachineValue
  cases core s.machine with
  | error e => exact hs.trans (Steady.of_eq rfl rfl rfl)
  | ok p => exact hk p.1 p.2

private theorem machineWalk_liftMachine {β : Type} {P : β → Prop} {s : Frame.State}
    {core : Machine → Except (ExceptionalHalt × Machine) Machine}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : Steady s0 s) (hk : ∀ m, Walk (Steady s0) P (k (s.withMachine m))) :
    Walk (Steady s0) P (s.liftMachine core >>= k) := by
  unfold Frame.State.liftMachine
  cases core s.machine with
  | error e => exact hs.trans (Steady.of_eq rfl rfl rfl)
  | ok m => exact hk m

private theorem machineWalk_pop {β : Type} {P : β → Prop} {s : Frame.State}
    {k : U256 × Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : Steady s0 s) (hk : ∀ a m, Walk (Steady s0) P (k (a, s.withMachine m))) :
    Walk (Steady s0) P (s.pop >>= k) := machineWalk_liftMachineValue hs hk

private theorem machineWalk_popToNat {β : Type} {P : β → Prop} {s : Frame.State}
    {k : Nat × Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : Steady s0 s) (hk : ∀ a m, Walk (Steady s0) P (k (a, s.withMachine m))) :
    Walk (Steady s0) P (s.popToNat >>= k) := machineWalk_liftMachineValue hs hk

private theorem machineWalk_popToAddress {β : Type} {P : β → Prop} {s : Frame.State}
    {k : Address × Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : Steady s0 s) (hk : ∀ a m, Walk (Steady s0) P (k (a, s.withMachine m))) :
    Walk (Steady s0) P (s.popToAddress >>= k) := machineWalk_liftMachineValue hs hk

private theorem machineWalk_chargeGas {β : Type} {P : β → Prop} {s : Frame.State} {cost : Nat}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : Steady s0 s) (hk : ∀ m, Walk (Steady s0) P (k (s.withMachine m))) :
    Walk (Steady s0) P (s.chargeGas cost >>= k) := machineWalk_liftMachine hs hk

private theorem machineWalk_chargeStateGas {β : Type} {P : β → Prop} {s : Frame.State} {cost : Nat}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : Steady s0 s) (hk : ∀ m, Walk (Steady s0) P (k (s.withMachine m))) :
    Walk (Steady s0) P (s.chargeStateGas cost >>= k) := machineWalk_liftMachine hs hk

private theorem machineWalk_push {β : Type} {P : β → Prop} {s : Frame.State} {x : U256}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : Steady s0 s) (hk : ∀ m, Walk (Steady s0) P (k (s.withMachine m))) :
    Walk (Steady s0) P (s.push x >>= k) := machineWalk_liftMachine hs hk

private theorem machineWalk_ok {β : Type} {P : β → Prop} {s : Frame.State}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hk : Walk (Steady s0) P (k s)) : Walk (Steady s0) P (Except.ok s >>= k) := hk

private theorem machineWalk_assert {β : Type} {P : β → Prop} {p : Prop} [Decidable p] {e : ExceptionalHalt × Frame.State}
    {k : Unit → Except (ExceptionalHalt × Frame.State) β}
    (he : Steady s0 e.2) (hk : Walk (Steady s0) P (k ())) : Walk (Steady s0) P (Except.assert p e >>= k) := by
  unfold Except.assert
  split
  · exact hk
  · exact he

private theorem machineWalk_assertDynamic {β : Type} {P : β → Prop} {s : Frame.State}
    {k : Unit → Except (ExceptionalHalt × Frame.State) β}
    (he : Steady s0 s) (hk : Walk (Steady s0) P (k ())) : Walk (Steady s0) P (s.assertDynamic ctx' >>= k) :=
  machineWalk_assert he hk

private theorem machineWalk_if {β : Type} {P : β → Prop} {c : Prop} [Decidable c]
    {t e : Except (ExceptionalHalt × Frame.State) β}
    (ht : Walk (Steady s0) P t) (he : Walk (Steady s0) P e) : Walk (Steady s0) P (if c then t else e) := by
  split
  · exact ht
  · exact he

private theorem machineWalk_done {t : Frame.State} (h : Steady s0 t) :
    MessageWalk ctx s0 (pure (.done (.ok t))) := h

private theorem machineWalk_tail {o : MessageOp.Outcome} (h : MessagePost ctx s0 o) :
    MessageWalk ctx s0 (pure o) := h

private theorem prepareCall_post {S : Frame.State} {gas value caller target addr transfer static
    ii il oi ol code disabled} (hS : Steady s0 S)
    (hl : target = ctx.recipient ∨ code.size = 0 ∨ (S.state.get target).code.size ≠ 0) :
    MessagePost ctx s0 (prepareCall.step ctx S gas value caller target addr transfer static ii il
      oi ol code disabled) := by
  unfold prepareCall.step
  dsimp only
  split
  · apply post_ofExcept
    exact machineWalk_push (hS.trans (Steady.of_eq rfl rfl rfl)) fun m =>
      machineWalk_done (hS.trans (Steady.of_eq rfl rfl rfl))
  · refine ⟨hS.trans (Steady.of_eq rfl rfl rfl), ?_⟩
    rcases hl with h | h | h
    exacts [.inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inr h)))]

private theorem prepareCallAmsterdam_post {S : Frame.State} {rules gas reservoir value caller target
    addr transfer static ii il oi ol code disabled charged insufficient} (hS : Steady s0 S)
    (hl : target = ctx.recipient ∨ code.size = 0 ∨ (S.state.get target).code.size ≠ 0) :
    MessagePost ctx s0 (prepareCallAmsterdam.step ctx rules S gas reservoir value caller target addr
      transfer static ii il oi ol code disabled charged insufficient) := by
  unfold prepareCallAmsterdam.step
  dsimp only
  split
  · apply post_ofExcept
    cases charged <;>
    exact machineWalk_push (hS.trans (Steady.of_eq rfl rfl rfl)) fun m =>
      machineWalk_done (hS.trans (Steady.of_eq rfl rfl rfl))
  · refine ⟨hS.trans (Steady.of_eq rfl rfl rfl), ?_⟩
    rcases hl with h | h | h
    exacts [.inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inr h)))]

theorem Steady.withMachine {s0 s : Frame.State} (h : Steady s0 s) (m : Machine) :
    Steady s0 (s.withMachine m) := h.trans (Steady.of_eq rfl rfl rfl)

theorem Steady.addAccessedAddress' {s0 s : Frame.State} (h : Steady s0 s) (a : Address) :
    Steady s0 (s.addAccessedAddress a) := h.trans (Steady.of_eq rfl rfl rfl)

theorem Steady.recordAccountRead {s0 s : Frame.State} (h : Steady s0 s) (rules : ForkRules)
    (a : Address) : Steady s0 (s.recordAccountRead rules a) :=
  h.trans (Steady.of_eq rfl (by simp only [Frame.State.recordAccountRead,
    Frame.State.createdAccounts, Frame.State.withTrail]; split <;> rfl) rfl)

theorem Steady.incrementNonce' {s0 s : Frame.State} (h : Steady s0 s) (a : Address) :
    Steady s0 (s.incrementNonce a) := h.trans (Steady.incrementNonce s a)

theorem Steady.accessDelegation {s0 s : Frame.State} (h : Steady s0 s) (rules : ForkRules)
    (a : Address) : Steady s0 (ForkRules.accessDelegation rules s a).2.2.2.2 :=
  let ⟨hs, hc, hr⟩ := accessDelegation_state rules s a
  h.trans (Steady.of_eq hr hc hs)

theorem Steady.completeDelegation {s0 s : Frame.State} (h : Steady s0 s) (d : Bool) (a : Address) :
    Steady s0 (completeDelegationAccess s d a).2 := by
  cases d
  · exact h
  · exact h.addAccessedAddress' a

theorem Steady.accessRule {s0 s : Frame.State} (h : Steady s0 s) (acc : AccessSchedule) (x : Address) :
    Steady s0 (match acc with | .eip2929 => s.addAccessedAddress x | .flat _ => s) := by
  cases acc
  · exact h
  · exact h.addAccessedAddress' x

theorem Steady.readMemory' {s0 s : Frame.State} (h : Steady s0 s) (i n : Nat) :
    Steady s0 (s.readMemory i n).2 := h.withMachine _

theorem Steady.setBalance' {s0 s : Frame.State} (h : Steady s0 s) (a : Address) (v : U256) :
    Steady s0 (s.setBalance a v) := h.trans (Steady.setBalance s a v)

theorem Steady.addBalance' {s0 s : Frame.State} (h : Steady s0 s) (a : Address) (v : U256) :
    Steady s0 (s.addBalance a v) := h.trans (Steady.addBalance s a v)

theorem Steady.creditBeneficiary' {s0 s : Frame.State} (h : Steady s0 s) (rules : ForkRules)
    (a : Address) (v : U256) : Steady s0 (s.creditBeneficiary rules a v) :=
  h.trans (Steady.creditBeneficiary rules s a v)

theorem Steady.emitTransferLog' {s0 s : Frame.State} (h : Steady s0 s) (a b : Address) (v : U256) :
    Steady s0 (s.emitTransferLog a b v) := h.trans (Steady.emitTransferLog s a b v)

theorem Steady.creditSelfdestructRefund' {s0 s : Frame.State} (h : Steady s0 s) (rules : ForkRules)
    (p : Prop) [Decidable p] : Steady s0 (s.creditSelfdestructRefund rules p) :=
  h.trans (Steady.creditSelfdestructRefund rules p s)

theorem Steady.addSelfDestruct' {s0 s : Frame.State} (h : Steady s0 s) (a : Address) :
    Steady s0 (s.addSelfDestruct a) := h.trans (Steady.of_eq rfl rfl rfl)

theorem Steady.if_fst {s0 a b : Frame.State} {n m : Nat} {c : Prop} [Decidable c]
    (ha : Steady s0 a) (hb : Steady s0 b) : Steady s0 (if c then (a, n) else (b, m)).1 := by
  split
  · exact ha
  · exact hb

theorem Steady.of_subtractBalance {s0 s t : Frame.State} {a : Address} {v : U256} (hs : Steady s0 s)
    (h : s.subtractBalance a v = some t) : Steady s0 t := hs.trans (Steady.subtractBalance h)

theorem Steady.if' {s0 a b : Frame.State} {c : Prop} [Decidable c] (ha : Steady s0 a)
    (hb : Steady s0 b) : Steady s0 (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- Close `Steady s0 t` for a state `t` built by steady primitives from a state steady from
`s0`. -/
syntax "steady_leaf" : tactic
macro_rules | `(tactic| steady_leaf) => `(tactic| with_reducible assumption)
macro_rules | `(tactic| steady_leaf) => `(tactic| exact Steady.refl _)
macro_rules | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.withMachine); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.addAccessedAddress'); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.recordAccountRead); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.incrementNonce'); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.accessDelegation); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.completeDelegation); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.readMemory'); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.setBalance'); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.addBalance'); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.creditBeneficiary'); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.emitTransferLog'); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.creditSelfdestructRefund'); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.addSelfDestruct'); steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| ((with_reducible apply Steady.if_fst) <;> steady_leaf))
macro_rules
  | `(tactic| steady_leaf) => `(tactic| (refine Steady.of_subtractBalance ?_ (by assumption); steady_leaf))


private theorem prepareCreate_post {S : Frame.State} {value addr i len} (hS : Steady s0 S) :
    MessagePost ctx s0 (prepareCreate.step ctx S value addr i len) := by
  unfold prepareCreate.step
  apply post_ofExcept
  dsimp only
  apply machineWalk_assert (by steady_leaf)
  apply machineWalk_assertDynamic (by steady_leaf)
  split
  · exact machineWalk_push (by steady_leaf) fun m => machineWalk_done (by steady_leaf)
  · split
    · exact machineWalk_push (by steady_leaf) fun m => machineWalk_done (by steady_leaf)
    · exact ⟨by dsimp only; steady_leaf, .inl rfl⟩

private theorem prepareCreateAmsterdam_post {S : Frame.State} {rules value addr i len}
    (hS : Steady s0 S) :
    MessagePost ctx s0 (prepareCreateAmsterdam.step ctx rules S value addr i len) := by
  unfold prepareCreateAmsterdam.step
  apply post_ofExcept
  dsimp only
  split
  · exact machineWalk_push (by steady_leaf) fun m => machineWalk_done (by steady_leaf)
  · split
    on_goal 1 => refine machineWalk_chargeStateGas ?_ fun m => ?_; on_goal 1 => steady_leaf
    on_goal 2 => refine machineWalk_ok ?_
    all_goals
      try dsimp only
      split
      · exact machineWalk_push (by steady_leaf) fun m => machineWalk_done (by steady_leaf)
      · exact ⟨by dsimp only; steady_leaf, .inl rfl⟩

/-- The liveness side condition of a call-family spawn. -/
local macro "live_tail" : tactic => `(tactic| first
  | exact .inl rfl
  | exact .inr (code_accessDelegation _ _ _)
  | exact .inr (code_delegationCost _ _ _ _ rfl))

local macro "message_walk" : tactic => `(tactic| repeat' (first
  | (with_reducible apply machineWalk_if)
  | ((with_reducible apply machineWalk_pop); (solve | steady_leaf); intro _ _; try dsimp only)
  | ((with_reducible apply machineWalk_popToNat); (solve | steady_leaf); intro _ _; try dsimp only)
  | ((with_reducible apply machineWalk_popToAddress); (solve | steady_leaf); intro _ _; try dsimp only)
  | ((with_reducible apply machineWalk_chargeGas); (solve | steady_leaf); intro _; try dsimp only)
  | ((with_reducible apply machineWalk_chargeStateGas); (solve | steady_leaf); intro _; try dsimp only)
  | ((with_reducible apply machineWalk_ok); try dsimp only)
  | ((with_reducible apply machineWalk_push); (solve | steady_leaf); intro _; try dsimp only)
  | ((with_reducible apply machineWalk_assert); (solve | steady_leaf); try dsimp only)
  | ((with_reducible apply machineWalk_assertDynamic); (solve | steady_leaf); try dsimp only)
  | ((with_reducible apply machineWalk_done); steady_leaf)
  | ((with_reducible apply machineWalk_tail); first
      | (apply prepareCall_post; steady_leaf; live_tail)
      | (apply prepareCallAmsterdam_post; steady_leaf; live_tail)
      | (apply prepareCreate_post; steady_leaf)
      | (apply prepareCreateAmsterdam_post; steady_leaf))
  | ((apply (Walk.error_iff _).mpr); steady_leaf)))

/-- One message operation's walk, under each state-gas regime, as its own declaration. -/
local macro "message_post " name:ident " for " op:term : command =>
  `(private theorem $name (ctx : CallContext) {s0 s : Frame.State} (h : Steady s0 s) :
      MessagePost ctx s0 (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step]
    rcases hacc : ctx.block.rules.access with _ | _ <;> split <;> (try simp only [hacc]) <;>
      apply post_ofExcept <;> message_walk)

message_post call_post for .call
message_post callcode_post for .callcode
message_post delegatecall_post for .delegatecall
message_post staticcall_post for .staticcall
message_post create_post for .create

private theorem create2_post (ctx : CallContext) {s0 s : Frame.State} (h : Steady s0 s) :
    MessagePost ctx s0 (MessageOp.step ctx s .create2) := by
  simp only [MessageOp.step]
  cases ctx.block.rules.opcodes.create2 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact h.withMachine _
  | true =>
    simp only [↓reduceIte]
    split <;> apply post_ofExcept <;> message_walk

end walk

/-- A message instruction's outcome is steady from its start, and a child it spawns starts live. -/
theorem MessageOp.step_post (ctx : CallContext) {s0 s : Frame.State} (h : Steady s0 s)
    (op : Jaune.MessageOp) : MessagePost ctx s0 (MessageOp.step ctx s op) := by
  cases op with
  | call => exact call_post ctx h
  | callcode => exact callcode_post ctx h
  | delegatecall => exact delegatecall_post ctx h
  | staticcall => exact staticcall_post ctx h
  | create => exact create_post ctx h
  | create2 => exact create2_post ctx h

/-! ### The `SSTORE` refund arithmetic -/

/-- Every fork's `SSTORE` refund subtracts at most one clear refund, and only when it writes a
non-zero value over a slot that was non-zero at the start of the transaction and is zero now; it
adds at least one clear refund when it clears a slot that is non-zero now and was at the start. -/
theorem sstore_refund_bounds (rules : ForkRules) (n o c : U256) (rc : Int)
    (sload : ∀ g, rules.access = .flat g → g.sload ≤ Gas.sstoreResetGas) :
    let f := (SstoreRow.ofRules rules).refundCounter n o c rc
    let R : Int := rules.gas.sstoreClearsSchedule
    (o ≠ 0 → c = 0 → n ≠ 0 → rc - R ≤ f) ∧ (o ≠ 0 → c ≠ 0 → n = 0 → rc + R ≤ f) ∧
      (¬(o ≠ 0 ∧ c = 0 ∧ n ≠ 0) → rc ≤ f) := by
  intro f R
  have hR : 0 ≤ R := Int.natCast_nonneg _
  simp only [f, R, SstoreRow.ofRules]
  have set : Gas.sstoreResetGas ≤ Gas.sstoreSetGas := by decide
  cases hs : rules.stateGas with
  | some state =>
    simp only [sstoreAmsterdamRefundCounter]
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> split_ifs <;> simp_all <;> omega
  | none =>
    cases hn : rules.sstore.netMetering
    · simp only [sstoreLegacyRefundCounter]
      refine ⟨?_, ?_, ?_⟩ <;> intros <;> split_ifs <;> simp_all <;> omega
    · cases ha : rules.access with
      | flat g =>
        have hg := sload g ha
        simp only [sstoreFlatRefundCounter]
        refine ⟨?_, ?_, ?_⟩ <;> intros <;> split_ifs <;> simp_all <;> omega
      | eip2929 =>
        simp only [sstoreNewRefundCounter, Gas.sstoreResetGas, Gas.coldSloadCost,
          Gas.warmStorageReadCost, Gas.sstoreSetGas]
        refine ⟨?_, ?_, ?_⟩ <;> intros <;> split_ifs <;> simp_all <;> omega

/-- On every fork the flat no-op price is below the reset price, so a flat restore refund is not
negative. -/
theorem Fork.ruleSet_sload_le (f : Fork) :
    ∀ g, f.ruleSet.access = .flat g → g.sload ≤ Gas.sstoreResetGas := by
  intro g h
  cases f <;> simp [Fork.ruleSet] at h <;> cases h <;> decide

/-- What a successful `SSTORE` does to the refund counter, the account state and the created
accounts. -/
theorem sstore_effect {x : Frame.Running} {s : Frame.State} (h : PlainOp.step x .sstore = .ok s) :
    s.createdAccounts = x.state.createdAccounts ∧ ∃ key n,
      s.refund = (SstoreRow.ofRules x.context.block.rules).refundCounter n
        (x.state.originalStorageValue x.context.tx.originalState x.context.recipient key)
        (x.state.storageValue x.context.recipient key) x.state.refund ∧
      s.state = x.state.state.setStorageValue x.context.recipient key n := by
  rw [← SstoreRow.ofRules_run_eq] at h
  unfold Frame.State.liftStore at h
  split at h
  · cases h
  · rename_i m touch hrow
    cases h
    obtain ⟨key, n, _, _, _, _, _, _, _, _, _, rfl⟩ := SstoreRow.step_ok hrow
    refine ⟨Frame.State.applyStoreTouch_createdAccounts .., key, n, ?_, ?_⟩ <;>
      simp only [Frame.State.applyStoreTouch, Frame.State.slotView] <;>
      repeat' split
    all_goals rfl

/-! ### Plain instructions and jumps -/

theorem applyReadTouch_createdAccounts (rules : ForkRules) (t : ReadTouch) (s : Frame.State) :
    (s.applyReadTouch rules t).createdAccounts = s.createdAccounts := by
  unfold Frame.State.applyReadTouch
  rcases t with ⟨warmed, read⟩
  rcases warmed with _ | ⟨b⟩ | ⟨b, k⟩ <;> rcases read with _ | ⟨c⟩ | ⟨c, l⟩
  all_goals simp only [Frame.State.recordAccountRead, Frame.State.recordStorageRead,
    Frame.State.createdAccounts, Frame.State.withTrail]
  all_goals first | rfl | (split <;> rfl)

theorem applyReadTouch_steady (rules : ForkRules) (t : ReadTouch) (s : Frame.State) :
    Steady s (s.applyReadTouch rules t) := by
  refine Steady.of_eq ?_ (applyReadTouch_createdAccounts rules t s) ?_ <;>
  · unfold Frame.State.applyReadTouch
    rcases t with ⟨warmed, read⟩
    rcases warmed with _ | ⟨b⟩ | ⟨b, k⟩ <;> rcases read with _ | ⟨c⟩ | ⟨c, l⟩ <;> rfl

/-- A plain instruction keeps the created accounts on both channels. -/
theorem Family.step_createdAccounts {f : Family} {x : Frame.Running} {s : Frame.State}
    {e : ExceptionalHalt} (h : f.step x = .ok s ∨ f.step x = .error (e, s)) :
    s.createdAccounts = x.state.createdAccounts := by
  cases f with
  | word row | shuffle row | memory row =>
    simp only [Family.step, Frame.State.liftMachine] at h
    split at h <;> rcases h with h | h <;> cases h <;> rfl
  | log row =>
    simp only [Family.step, Frame.State.liftLog] at h
    split at h <;> rcases h with h | h <;> cases h <;> rfl
  | read row =>
    simp only [Family.step, Frame.State.liftRead] at h
    split at h <;> rcases h with h | h <;> cases h <;> exact applyReadTouch_createdAccounts ..
  | store kind =>
    cases kind <;> simp only [Family.step, Frame.State.liftStore] at h <;> split at h <;>
      rcases h with h | h <;> cases h <;> exact Frame.State.applyStoreTouch_createdAccounts ..

/-- A plain instruction other than `SSTORE` that goes on is steady. -/
theorem Family.step_steady {f : Family} (hf : f ≠ .store .persistent) {x : Frame.Running}
    {s : Frame.State} (h : f.step x = .ok s) : Steady x.state s := by
  cases f with
  | word row | shuffle row | memory row =>
    simp only [Family.step, Frame.State.liftMachine] at h
    split at h
    · cases h
    · cases h; exact Steady.of_eq rfl rfl rfl
  | log row =>
    simp only [Family.step, Frame.State.liftLog] at h
    split at h
    · cases h
    · cases h; exact Steady.of_eq rfl rfl rfl
  | read row =>
    simp only [Family.step, Frame.State.liftRead] at h
    split at h
    · cases h
    · cases h; exact (Steady.of_eq rfl rfl rfl).trans (applyReadTouch_steady _ _ _)
  | store kind =>
    cases kind with
    | persistent => exact absurd rfl hf
    | transient =>
      simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m touch hs
        cases h
        obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := TstoreRow.step_ok hs
        exact Steady.of_eq rfl rfl rfl

private theorem jump_walk (pc : Nat) (ctx : CallContext) (s : Frame.State) (j : JumpOp) :
    Walk (Steady s) (fun p : Nat × Frame.State => Steady s p.2) (JumpOp.stepCore pc ctx s j) := by
  cases j <;> simp only [JumpOp.stepCore]
  all_goals repeat' (first
    | (refine machineWalk_pop ?_ fun _ _ => ?_; try dsimp only)
    | (refine machineWalk_chargeGas ?_ fun _ => ?_; try dsimp only)
    | (unfold Except.assert; split)
    | split
    | (show Steady _ _; steady_leaf)
    | (refine machineWalk_ok ?_))
  all_goals simp only [bind, Except.bind, Walk]
  all_goals steady_leaf

/-- A jump keeps the state steady on both channels. -/
theorem JumpOp.step_walk (x : Frame.Running) (j : JumpOp) :
    Walk (Steady x.state) (fun r : Frame.Running => Steady x.state r.state) (JumpOp.step x j) := by
  have hw := jump_walk x.pc x.context x.state j
  unfold JumpOp.step
  cases hj : JumpOp.stepCore x.pc x.context x.state j with
  | error e => rw [hj] at hw; exact hw
  | ok p => rw [hj] at hw; exact hw

/-! ### Halts -/

/-- What a halt leaves: every exit it takes is steady from its start. -/
def HaltPost (s0 : Frame.State) (r : Except Fault Frame.Exit) : Prop :=
  ∀ e, r = .ok e → Steady s0 e.state

private theorem catchHalt_post {s0 : Frame.State}
    {x : Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)}
    (hx : Walk (Steady s0) (HaltPost s0) x) : HaltPost s0 (Frame.Exit.catchHalt x) := by
  cases x with
  | error e =>
    intro e' he
    cases he
    exact hx
  | ok r => exact hx

private theorem halt_exit {s0 t : Frame.State} {f : Frame.State → Frame.Exit}
    (hf : ∀ u, (f u).state = u) (h : Steady s0 t) :
    Walk (ε := ExceptionalHalt) (Steady s0) (HaltPost s0) (pure (.ok (f t))) := by
  intro e he
  cases he
  rw [hf]
  exact h

private theorem halt_fault {s0 : Frame.State} {f : Fault} :
    Walk (ε := ExceptionalHalt) (Steady s0) (HaltPost s0) (pure (.error f)) := by
  intro e he
  cases he

local macro "halt_walk" : tactic => `(tactic| repeat' (first
    | (refine machineWalk_pop ?_ fun _ _ => ?_; try dsimp only)
    | (refine machineWalk_popToNat ?_ fun _ _ => ?_; try dsimp only)
    | (refine machineWalk_popToAddress ?_ fun _ _ => ?_; try dsimp only)
    | (refine machineWalk_chargeGas ?_ fun _ => ?_; try dsimp only)
    | (refine machineWalk_chargeStateGas ?_ fun _ => ?_; try dsimp only)
    | (refine machineWalk_assertDynamic ?_ ?_; try dsimp only)
    | (refine machineWalk_assert ?_ ?_; try dsimp only)
    | (refine halt_exit (fun _ => rfl) ?_)
    | exact halt_fault
    | (show Steady _ _; steady_leaf)))

private theorem revert_post (ctx : CallContext) (s : Frame.State) :
    HaltPost s (HaltOp.step ctx s .revert) := by
  simp only [HaltOp.step]
  apply catchHalt_post
  halt_walk

private theorem return_post (ctx : CallContext) (s : Frame.State) :
    HaltPost s (HaltOp.step ctx s .return_) := by
  simp only [HaltOp.step]
  apply catchHalt_post
  halt_walk

local macro "selfdestruct_end" : tactic => `(tactic| (
  split
  · exact halt_fault
  · split <;> refine halt_exit (fun _ => rfl) ?_ <;> steady_leaf))

private theorem selfdestruct_post_none (ctx : CallContext) (s : Frame.State)
    (hg : ctx.block.rules.stateGas = none) :
    HaltPost s (HaltOp.step ctx s .selfdestruct) := by
  simp only [HaltOp.step]
  split
  · apply catchHalt_post
    refine machineWalk_popToAddress (Steady.refl s) fun d m => ?_
    dsimp only
    have hu := ((Steady.refl s).withMachine m |>.recordAccountRead ctx.block.rules d
      |>.recordAccountRead ctx.block.rules ctx.recipient)
    generalize Frame.State.recordAccountRead ctx.block.rules ctx.recipient
      (Frame.State.recordAccountRead ctx.block.rules d (s.withMachine m)) = u at hu ⊢
    rcases hacc : ctx.block.rules.access with _ | g
    · refine machineWalk_chargeGas hu fun m' => ?_
      refine machineWalk_assertDynamic (hu.withMachine m') ?_
      selfdestruct_end
    · dsimp only
      split
      · refine machineWalk_chargeGas (hu.addAccessedAddress' d) fun m' => ?_
        refine machineWalk_assertDynamic ((hu.addAccessedAddress' d).withMachine m') ?_
        selfdestruct_end
      · refine machineWalk_chargeGas hu fun m' => ?_
        refine machineWalk_assertDynamic (hu.withMachine m') ?_
        selfdestruct_end
  · rename_i h; rw [hg] at h; cases h

private theorem selfdestruct_post_some (ctx : CallContext) (s : Frame.State) {state : StateGasRules}
    (hg : ctx.block.rules.stateGas = some state) :
    HaltPost s (HaltOp.step ctx s .selfdestruct) := by
  simp only [HaltOp.step]
  split
  · rename_i h; rw [hg] at h; cases h
  · apply catchHalt_post
    refine machineWalk_assertDynamic (Steady.refl s) ?_
    refine machineWalk_popToAddress (Steady.refl s) fun d m => ?_
    dsimp only
    refine machineWalk_assert ((Steady.refl s).withMachine m) ?_
    try dsimp only
    split
    all_goals
      refine machineWalk_chargeGas (by steady_leaf) fun m' => ?_
      refine machineWalk_chargeStateGas (by steady_leaf) fun m'' => ?_
      selfdestruct_end

private theorem selfdestruct_post (ctx : CallContext) (s : Frame.State) :
    HaltPost s (HaltOp.step ctx s .selfdestruct) := by
  cases hg : ctx.block.rules.stateGas with
  | none => exact selfdestruct_post_none ctx s hg
  | some state => exact selfdestruct_post_some ctx s hg

/-- A halt keeps the state steady on every exit it takes. -/
theorem HaltOp.step_steady (ctx : CallContext) (s : Frame.State) (l : HaltOp) :
    HaltPost s (HaltOp.step ctx s l) := by
  cases l with
  | stop => intro e he; cases he; exact Steady.refl s
  | revert => exact revert_post ctx s
  | return_ => exact return_post ctx s
  | selfdestruct => exact selfdestruct_post ctx s

/-! ### Growth of the live accounts -/

/-- What every transition of a frame keeps: the created accounts, and every live account. -/
def Grow (s t : Frame.State) : Prop :=
  (∀ a, a ∈ s.createdAccounts → a ∈ t.createdAccounts) ∧
    ∀ a, Live s.state s.createdAccounts a → Live t.state t.createdAccounts a

theorem Grow.refl (s : Frame.State) : Grow s s := ⟨fun _ h => h, fun _ h => h⟩

theorem Grow.trans {s t u : Frame.State} (h₁ : Grow s t) (h₂ : Grow t u) : Grow s u :=
  ⟨fun a h => h₂.1 a (h₁.1 a h), fun a h => h₂.2 a (h₁.2 a h)⟩

theorem Steady.grow {s t : Frame.State} (h : Steady s t) : Grow s t :=
  ⟨h.2.1, fun _ hl => Live.of_steady h hl⟩

/-! ### `SSTORE` -/

/-- `SSTORE` keeps the invariant, for some list of cleared slots. -/
theorem sstore_invariant {b : Int} {L : List (Address × U256)} {x : Frame.Running} {s : Frame.State}
    (hi : Invariant b L x) (hl : Live x.state.state x.state.createdAccounts x.context.recipient)
    (sload : ∀ g, x.context.block.rules.access = .flat g → g.sload ≤ Gas.sstoreResetGas)
    (h : PlainOp.step x .sstore = .ok s) :
    Grow x.state s ∧ ∃ L', Cover x.context.tx.originalState s.state s.createdAccounts L' ∧
      (x.context.block.rules.gas.sstoreClearsSchedule : Int) * L'.length ≤ b + s.refund := by
  obtain ⟨hC, key, n, hr, hs⟩ := sstore_effect h
  have hcode : ∀ a, (s.state.get a).code = (x.state.state.get a).code := by
    intro a
    rw [hs]
    by_cases ha : x.context.recipient = a
    · subst ha; rw [State.setStorageValue_get_self]
    · rw [State.setStorageValue_get_ne _ ha]
  have hstor : ∀ a k, (a, k) ≠ (x.context.recipient, key) →
      (s.state.get a).storage.get k = (x.state.state.get a).storage.get k := by
    intro a k hne
    rw [hs]
    by_cases ha : x.context.recipient = a
    · subst ha
      rw [State.setStorageValue_get_self]
      exact Storage.get_set_ne _ (fun (hk : key = k) => hne (by rw [hk])) _
    · rw [State.setStorageValue_get_ne _ ha]
  have hself : (s.state.get x.context.recipient).storage.get key = n := by
    rw [hs, State.setStorageValue_get_self]
    exact Storage.get_set_self _ _ _
  refine ⟨⟨fun a ha => hC ▸ ha, fun a ha => ?_⟩, ?_⟩
  · rcases ha with ha | ha
    · exact .inl (hC ▸ ha)
    · exact .inr (by rw [hcode]; exact ha)
  set o := x.context.tx.originalState
  set rcp := x.context.recipient
  have cover := hi.cover
  have budget := hi.budget
  obtain ⟨bsub, badd, bkeep⟩ := sstore_refund_bounds x.context.block.rules n
    (x.state.originalStorageValue o rcp key) (x.state.storageValue rcp key) x.state.refund sload
  rw [← hr] at bsub badd bkeep
  -- Every slot other than the written one is covered as before.
  have other : ∀ a k, a ∉ s.createdAccounts → (s.state.get a).code.size ≠ 0 →
      (o.get a).storage.get k ≠ 0 → (s.state.get a).storage.get k = 0 →
      (a, k) ≠ (rcp, key) → (a, k) ∈ L := by
    intro a k ha hc ho hz hne
    rw [hC] at ha
    rw [hcode] at hc
    rw [hstor a k hne] at hz
    exact cover a k ha hc ho hz
  by_cases hin : rcp ∈ x.state.createdAccounts
  · -- A created recipient's original value is zero: the refund never falls.
    refine ⟨L, fun a k ha hc ho hz => other a k ha hc ho hz ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; exact ha (hC ▸ hin)
    · have := bkeep (by simp [Frame.State.originalStorageValue, hin])
      omega
  · have horig : x.state.originalStorageValue o rcp key = (o.get rcp).storage.get key := by
      simp [Frame.State.originalStorageValue, hin]
    rw [horig] at bsub badd bkeep
    have hlive : (x.state.state.get rcp).code.size ≠ 0 := by
      rcases hl with h' | h'
      · exact absurd h' hin
      · exact h'
    have hcur : x.state.storageValue rcp key = (x.state.state.get rcp).storage.get key := rfl
    rw [hcur] at bsub badd bkeep
    by_cases ho : (o.get rcp).storage.get key = 0
    · refine ⟨L, fun a k ha hc ho' hz => ?_, ?_⟩
      · by_cases hne : (a, k) = (rcp, key)
        · cases hne; exact absurd ho ho'
        · exact other a k ha hc ho' hz hne
      · have := bkeep (fun h' => h'.1 ho); omega
    · by_cases hc0 : (x.state.state.get rcp).storage.get key = 0
      · by_cases hn : n = 0
        · refine ⟨L, fun a k ha hc ho' hz => ?_, ?_⟩
          · by_cases hne : (a, k) = (rcp, key)
            · cases hne; exact cover rcp key hin hlive ho' hc0
            · exact other a k ha hc ho' hz hne
          · have := bkeep (fun h' => h'.2.2 hn); omega
        · -- The slot is written back to non-zero: its clear refund is taken back.
          have hmem : (rcp, key) ∈ L := cover rcp key hin hlive ho hc0
          refine ⟨L.erase (rcp, key), fun a k ha hc ho' hz => ?_, ?_⟩
          · by_cases hne : (a, k) = (rcp, key)
            · cases hne; rw [hself] at hz; exact absurd hz hn
            · exact (List.mem_erase_of_ne hne).2 (other a k ha hc ho' hz hne)
          · have hlen := List.length_erase_of_mem hmem
            have hpos : 0 < L.length := List.length_pos_of_mem hmem
            have := bsub ho hc0 hn
            rw [hlen]
            have hc : (((L.length - 1 : Nat)) : Int) = (L.length : Int) - 1 := by omega
            rw [hc, Int.mul_sub, Int.mul_one]
            omega
      · by_cases hn : n = 0
        · -- The slot is cleared: its clear refund is granted.
          refine ⟨(rcp, key) :: L, fun a k ha hc ho' hz => ?_, ?_⟩
          · by_cases hne : (a, k) = (rcp, key)
            · cases hne; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (other a k ha hc ho' hz hne)
          · have := badd ho hc0 hn
            simp only [List.length_cons]
            rw [Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]
            omega
        · refine ⟨L, fun a k ha hc ho' hz => ?_, ?_⟩
          · by_cases hne : (a, k) = (rcp, key)
            · cases hne; rw [hself] at hz; exact absurd hz hn
            · exact other a k ha hc ho' hz hne
          · have := bkeep (fun h' => hc0 h'.2.1); omega

/-! ### One step -/

/-- What one step leaves: a stop keeps the created accounts and a finish is steady; going on is
steady or an `SSTORE`; a spawn hands its child a steady checkpoint and a live start. -/
def StepPost (r : Frame.Running) : Step → Prop
  | .exit e => (∀ a, a ∈ r.state.createdAccounts → a ∈ e.state.createdAccounts) ∧
      ∀ out t, e = .finished out t → Steady r.state t
  | .next _ s => Steady r.state s ∨ PlainOp.step r .sstore = .ok s
  | .spawn child _ _ => Steady r.state child.checkpoint ∧ SpawnLive r.context child

private theorem family_post {f : Family} {x : Frame.Running} {pc : Nat}
    (hf : f = .store .persistent → f.step x = PlainOp.step x .sstore) :
    StepPost x (Step.ofHalt pc (f.step x)) := by
  cases hres : f.step x with
  | error e =>
    rcases e with ⟨reason, t⟩
    refine ⟨fun a ha => ?_, fun out t' he => by cases he⟩
    show a ∈ t.createdAccounts
    rw [Family.step_createdAccounts (.inr hres)]
    exact ha
  | ok t =>
    show Steady x.state t ∨ PlainOp.step x .sstore = .ok t
    by_cases hs : f = .store .persistent
    · exact .inr ((hf hs).symm.trans hres)
    · exact .inl (Family.step_steady hs hres)

theorem step_post {r : Frame.Running} {st : Step} (h : step r = .ok st) : StepPost r st := by
  unfold step at h
  split at h
  · cases h
    exact ⟨fun _ ha => ha, fun out t he => by cases he⟩
  · rename_i n _
    cases h
    cases n with
    | plain op =>
      exact family_post (fun hf => by
        show (PlainOp.family op).step _ = (PlainOp.family .sstore).step _
        rw [hf]; rfl)
    | push xs _ => exact family_post (fun hf => by cases hf)
    | dupn imm => exact family_post (fun hf => by cases hf)
    | swapn imm => exact family_post (fun hf => by cases hf)
    | exchange imm => exact family_post (fun hf => by cases hf)
    | message x =>
      have hp := MessageOp.step_post r.context (Steady.refl r.state) x
      simp only [NextOp.step]
      revert hp
      cases MessageOp.step r.context r.state x with
      | spawn child p => intro hp; exact hp
      | done res =>
        intro hp
        cases res with
        | ok t => exact .inl hp
        | error e =>
          rcases e with ⟨reason, t⟩
          exact ⟨fun a ha => hp.2.1 a ha, fun out t' he => by cases he⟩
  · rename_i j _
    cases h
    have hw := JumpOp.step_walk r j
    unfold Step.ofJump
    revert hw
    cases JumpOp.step r j with
    | error e =>
      rcases e with ⟨reason, t⟩
      intro hw
      exact ⟨fun a ha => hw.2.1 a ha, fun out t' he => by cases he⟩
    | ok r' => intro hw; exact .inl hw
  · rename_i l _
    have hp := HaltOp.step_steady r.context r.state l
    cases he : HaltOp.step r.context r.state l with
    | error f => rw [he] at h; cases h
    | ok e =>
      rw [he] at h
      cases h
      have hc := hp e he
      refine ⟨fun a ha => hc.2.1 a ha, fun out t het => ?_⟩
      subst het
      exact hc

/-- A frame with no code stops at once. -/
theorem step_of_code_size_eq_zero {r : Frame.Running} (h : r.context.code.size = 0) :
    step r = .ok (.exit (.finished [] r.state)) := by
  unfold step Frame.Running.getOp ByteArray.getOp
  rw [dif_neg (by omega)]
  rfl

/-- The `SSTORE` side condition every fork meets. -/
abbrev SloadBound (rules : ForkRules) : Prop :=
  ∀ g, rules.access = .flat g → g.sload ≤ Gas.sstoreResetGas

/-- A step that goes on keeps the invariant, for some list of cleared slots. -/
theorem next_invariant {b : Int} {L : List (Address × U256)} {r : Frame.Running} {pc : Nat}
    {s : Frame.State} (hi : Invariant b L r) (sload : SloadBound r.context.block.rules)
    (h : step r = .ok (.next pc s)) :
    Grow r.state s ∧ ∃ L', Invariant b L' ⟨pc, r.context, s⟩ := by
  have hp : StepPost r (.next pc s) := step_post h
  rcases hp with hc | hs
  · exact ⟨hc.grow, L, ⟨Cover.of_frozen hc.2.1 hc.2.2 hi.cover,
      Int.le_trans hi.budget (Int.add_le_add_left hc.1 b),
      hi.live.imp_right (Live.of_steady hc)⟩⟩
  · rcases hi.live with h0 | hl
    · rw [step_of_code_size_eq_zero h0] at h; cases h
    · obtain ⟨hg, L', hcov, hbud⟩ := sstore_invariant hi hl sload hs
      exact ⟨hg, L', ⟨hcov, hbud, .inr (hg.2 _ hl)⟩⟩

/-! ### Resuming the caller -/

/-- What a child's result gives its caller: the created accounts grow from the checkpoint, and a
success leaves its world covered within the caller's offset, with every account live at the
checkpoint still live. -/
def ResultPost (o : State) (R b : Int) (cp : Frame.State) (res : Frame.Result) : Prop :=
  (∀ a, a ∈ cp.createdAccounts → a ∈ res.trail.createdAccounts) ∧
    ∀ out g sg w sub tr, res = .success out g sg w sub tr →
      (∃ L', Cover o w.state tr.createdAccounts L' ∧ R * L'.length ≤ b + cp.refund + sub.refund) ∧
      ∀ a, Live cp.state cp.createdAccounts a → Live w.state tr.createdAccounts a

private theorem resume_success {o : State} {R b : Int} {rules : ForkRules} {cp : Frame.State}
    {m : Machine} {out g sg w sub tr}
    (hres : ResultPost o R b cp (.success out g sg w sub tr)) :
    let t : Frame.State := ⟨m, w, Substate.absorb rules cp.substate sub,
      cp.trail.absorb (Frame.Result.success out g sg w sub tr).trail⟩
    Grow cp t ∧ ∃ L', Cover o t.state t.createdAccounts L' ∧ R * L'.length ≤ b + t.refund := by
  obtain ⟨hc, hs⟩ := hres
  obtain ⟨⟨L', hcov', hb'⟩, hl⟩ := hs _ _ _ _ _ _ rfl
  refine ⟨⟨hc, hl⟩, L', hcov', ?_⟩
  show R * L'.length ≤ b + (cp.refund + sub.refund)
  omega

private theorem resume_failure {o : State} {R b : Int} {cp : Frame.State} {res : Frame.Result}
    {L : List (Address × U256)} {m : Machine} {sub : Substate} (hsub : sub.refund = cp.refund)
    (hcov : Cover o cp.state cp.createdAccounts L) (hbud : R * L.length ≤ b + cp.refund)
    (hres : ResultPost o R b cp res) :
    let t : Frame.State := ⟨m, cp.world, sub, cp.trail.absorb res.trail⟩
    Grow cp t ∧ ∃ L', Cover o t.state t.createdAccounts L' ∧ R * L'.length ≤ b + t.refund :=
  ⟨⟨hres.1, fun a hl => hl.imp (hres.1 a) id⟩, L, Cover.mono_created hres.1 hcov,
    by show R * L.length ≤ b + sub.refund; rw [hsub]; exact hbud⟩

/-- A resumed caller keeps the invariant, for some list of cleared slots. -/
theorem resume_invariant {o : State} {R b : Int} {rules : ForkRules} {p : Pending} {cp t : Frame.State}
    {res : Frame.Result} {L : List (Address × U256)} (hcov : Cover o cp.state cp.createdAccounts L)
    (hbud : R * L.length ≤ b + cp.refund) (hres : ResultPost o R b cp res)
    (h : resume rules p cp res = .ok (.ok t)) :
    Grow cp t ∧ ∃ L', Cover o t.state t.createdAccounts L' ∧ R * L'.length ≤ b + t.refund := by
  unfold resume at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals simp only [Except.ok.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals first
    | exact resume_success hres
    | exact resume_failure rfl hcov hbud hres

/-! ### Entering a child -/

theorem frozen_writeAccount_mem {C : AddressSet} {a : Address} (ha : a ∈ C) (w : State)
    (rule : EmptyRule) (f : Account → Account) : Frozen C w (w.writeAccount rule a f) := by
  intro b hb
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  rw [get_writeAccount_ne w rule hab]
  exact ⟨id, fun h => ⟨h, rfl⟩⟩

theorem frozen_setBalance (C : AddressSet) (w : State) (a : Address) (v : U256) :
    Frozen C w (w.setBalance a v) := by
  unfold State.setBalance
  exact frozen_writeAccount C w .erase a (fun ac => ac.withBalance v) rfl rfl

theorem frozen_transfer (C : AddressSet) {m : Message} {w w' : World}
    (h : m.transfer w = .ok w') : Frozen C w.state w'.state := by
  unfold Message.transfer at h
  split at h
  · rcases hs : w.subtractBalance m.context.caller m.context.value with _ | w₁ <;>
      rw [hs] at h
    · cases h
    · cases h
      have h1 : Frozen C w.state w₁.state := by
        simp only [World.subtractBalance, State.subtractBalance] at hs
        split_ifs at hs
        · simp at hs
        · simp only [bind, Option.bind, Option.some.injEq] at hs
          subst hs
          exact frozen_setBalance C _ _ _
      refine Frozen.trans (fun _ h => h) h1 ?_
      simp only [World.addBalance, World.clearStorageWritesIfEmpty, State.addBalance]
      exact frozen_setBalance C _ _ _
  · cases h; exact Frozen.refl C w.state

theorem frozen_enteredWorld (f : Frame) :
    Frozen f.enteredCreatedAccounts f.checkpoint.world.state f.enteredWorld.state := by
  unfold Frame.enteredWorld Frame.enteredCreatedAccounts
  cases f.message.kind with
  | call => exact Frozen.refl _ _
  | create =>
    have ha : f.message.context.recipient ∈
        f.checkpoint.trail.createdAccounts.insert f.message.context.recipient :=
      Std.HashSet.mem_insert_self
    simp only [World.createSetUp, World.clearStorageWritesIfEmpty, State.incrementNonce,
      State.setStorage]
    exact Frozen.trans (fun _ h => h) (frozen_writeAccount_mem ha _ _ _)
      (frozen_writeAccount_mem ha _ _ _)

theorem enteredCreatedAccounts_sub (f : Frame) :
    ∀ a, a ∈ f.checkpoint.createdAccounts → a ∈ f.enteredCreatedAccounts := by
  intro a ha
  unfold Frame.enteredCreatedAccounts
  cases f.message.kind with
  | call => exact ha
  | create => exact Std.HashSet.mem_insert.2 (.inr ha)

/-- A child's start is live in its recipient: it is a creation, it has no code, or its
recipient is live at the checkpoint. -/
abbrev ChildLive (f : Frame) : Prop :=
  f.message.kind = .create ∨ f.message.context.code.size = 0 ∨
    Live f.checkpoint.state f.checkpoint.createdAccounts f.message.context.recipient

/-- The frame entered from `start` after the value moves holds the invariant at any offset `c`
that covers the checkpoint's cleared slots together with `start`'s refund. -/
theorem entered_invariant {f : Frame} {start : Frame.State} {world : World} {c : Int}
    {L : List (Address × U256)}
    (hcov : Cover f.message.context.tx.originalState f.checkpoint.state
      f.checkpoint.createdAccounts L)
    (hbud : (f.message.context.block.rules.gas.sstoreClearsSchedule : Int) * L.length ≤
      c + start.refund)
    (hl : ChildLive f) (ht : f.message.transfer f.enteredWorld = .ok world) :
    let cr := Frame.entered f start world
    Grow f.checkpoint cr.state ∧ Invariant c L cr ∧
      (f.message.kind = .create → f.message.context.recipient ∈ cr.state.createdAccounts) := by
  intro cr
  have hf : Frozen f.enteredCreatedAccounts f.checkpoint.state world.state :=
    Frozen.trans (fun _ h => h) (frozen_enteredWorld f) (frozen_transfer _ ht)
  have hsub := enteredCreatedAccounts_sub f
  have hrc : f.message.kind = .create →
      f.message.context.recipient ∈ f.enteredCreatedAccounts := by
    intro hk
    unfold Frame.enteredCreatedAccounts
    rw [hk]
    exact Std.HashSet.mem_insert_self
  refine ⟨⟨hsub, fun a ha => Live.of_frozen hsub hf ha⟩,
    ⟨Cover.of_frozen hsub hf hcov, hbud, ?_⟩, hrc⟩
  show f.message.context.code.size = 0 ∨
    Live world.state f.enteredCreatedAccounts f.message.context.recipient
  rcases hl with hk | hz | hl
  · exact .inr (.inl (hrc hk))
  · exact .inl hz
  · exact .inr (Live.of_frozen hsub hf hl)

/-- A frame entered from `start` into the interpreter holds the invariant. -/
theorem enterWith_run_invariant {f : Frame} {start : Frame.State} {cr : Frame.Running} {c : Int}
    {L : List (Address × U256)}
    (hcov : Cover f.message.context.tx.originalState f.checkpoint.state
      f.checkpoint.createdAccounts L)
    (hbud : (f.message.context.block.rules.gas.sstoreClearsSchedule : Int) * L.length ≤
      c + start.refund)
    (hl : ChildLive f) (h : enterWith f start = .run cr) :
    Grow f.checkpoint cr.state ∧ Invariant c L cr ∧
      (f.message.kind = .create → f.message.context.recipient ∈ cr.state.createdAccounts) ∧
      cr.context = f.message.context := by
  have hrun : ∃ world, f.message.transfer f.enteredWorld = .ok world ∧
      cr = Frame.entered f start world := by
    unfold enterWith at h
    rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at h
    · cases h
    · refine ⟨world, rfl, ?_⟩
      rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at h
      · cases h; rfl
      · split at h
        · cases h
        · cases h; rfl
  obtain ⟨world, ht, rfl⟩ := hrun
  obtain ⟨hg, hi, hrc⟩ := entered_invariant hcov hbud hl ht
  exact ⟨hg, hi, hrc, rfl⟩

/-- A spawned child starts with the invariant its caller hands it, at the caller's offset plus
the checkpoint's refund. -/
theorem enter_run_invariant {f : Frame} {cr : Frame.Running} {b : Int} {L : List (Address × U256)}
    (hcov : Cover f.message.context.tx.originalState f.checkpoint.state
      f.checkpoint.createdAccounts L)
    (hbud : (f.message.context.block.rules.gas.sstoreClearsSchedule : Int) * L.length ≤
      b + f.checkpoint.refund)
    (hl : ChildLive f) (h : enter f = .run cr) :
    Grow f.checkpoint cr.state ∧ Invariant (b + f.checkpoint.refund) L cr ∧
      (f.message.kind = .create → f.message.context.recipient ∈ cr.state.createdAccounts) ∧
      cr.context = f.message.context :=
  enterWith_run_invariant (start := f.startState) hcov
    (by show _ ≤ b + f.checkpoint.refund + 0; omega) hl h

/-! ### Settling a child -/

/-- What a run of a frame gives at its exit: the created accounts grow, and a finish leaves its
world covered within the offset, with every account live at the start still live. -/
def RunPost (o : State) (R b : Int) (r : Frame.Running) (e : Frame.Exit) : Prop :=
  (∀ a, a ∈ r.state.createdAccounts → a ∈ e.state.createdAccounts) ∧
    ∀ out t, e = .finished out t →
      (∃ L', Cover o t.state t.createdAccounts L' ∧ R * L'.length ≤ b + t.refund) ∧
      ∀ a, Live r.state.state r.state.createdAccounts a → Live t.state t.createdAccounts a

theorem chargeDeposit_walk (rules : ForkRules) (code : Bytes) (s : Frame.State) :
    Walk (Steady s) (Steady s) (chargeDeposit rules code s) := by
  unfold chargeDeposit
  repeat' (first
    | (refine machineWalk_chargeGas ?_ fun _ => ?_; try dsimp only)
    | (show Steady _ _; steady_leaf)
    | (show Steady _ _ ∧ _; exact ⟨by steady_leaf, trivial⟩)
    | split)
  all_goals first
    | (show Steady _ _; steady_leaf)
    | (unfold Frame.State.chargeStateGas Frame.State.liftMachine
       split <;> exact (Steady.refl _).withMachine _ |>.trans (Steady.of_eq rfl rfl rfl))
    | skip

theorem settle_post {o : State} {R b : Int} {f : Frame} {cr : Frame.Running} {e : Frame.Exit}
    {res : Frame.Result} (hg : Grow f.checkpoint cr.state)
    (hrc : f.message.kind = .create → f.message.context.recipient ∈ cr.state.createdAccounts)
    (hrun : RunPost o R (b + f.checkpoint.refund) cr e) (h : settle f e = .ok res) :
    ResultPost o R b f.checkpoint res := by
  unfold settle at h
  have hc0 : ∀ a, a ∈ f.checkpoint.createdAccounts → a ∈ e.state.createdAccounts :=
    fun a ha => hrun.1 a (hg.1 a ha)
  cases e with
  | reverted output t =>
    cases h
    exact ⟨hc0, fun _ _ _ _ _ _ he => by cases he⟩
  | halted reason t =>
    cases h
    exact ⟨hc0, fun _ _ _ _ _ _ he => by cases he⟩
  | finished output t =>
    obtain ⟨⟨L', hcov, hbud⟩, hlive⟩ := hrun.2 output t rfl
    have hl0 : ∀ a, Live f.checkpoint.state f.checkpoint.createdAccounts a →
        Live t.state t.createdAccounts a := fun a ha => hlive a (hg.2 a ha)
    dsimp only at h
    split at h
    · cases h
      refine ⟨hc0, fun out g sg w sub tr he => ?_⟩
      cases he
      exact ⟨⟨L', hcov, by show _ ≤ b + f.checkpoint.refund + t.refund; omega⟩, hl0⟩
    · rename_i hk
      split at h
      · rename_i u hu
        cases h
        unfold depositCode at hu
        cases hd : chargeDeposit f.message.context.block.rules output
            (t.recordTouch f.message.context.block.rules true f.message.context.recipient) with
        | error x => rw [hd] at hu; cases hu
        | ok v =>
          rw [hd] at hu
          cases hu
          have hw := chargeDeposit_walk f.message.context.block.rules output
            (t.recordTouch f.message.context.block.rules true f.message.context.recipient)
          rw [hd] at hw
          have hv : Steady t v := (Steady.of_eq rfl rfl rfl).trans hw
          have hr : f.message.context.recipient ∈ v.createdAccounts :=
            hv.2.1 _ (hrun.1 _ (hrc hk))
          have hfz : Frozen v.createdAccounts v.state
              (v.setCode f.message.context.recipient ⟨⟨output⟩⟩).state := by
            show Frozen _ v.state (State.setCode v.state _ _)
            unfold State.setCode
            exact frozen_writeAccount_mem hr _ _ _
          have hct : Steady t (v.setCode f.message.context.recipient ⟨⟨output⟩⟩) :=
            hv.trans ⟨le_refl _, fun _ h => h, hfz⟩
          refine ⟨fun a ha => hct.2.1 a (hc0 a ha), fun out g sg w sub tr he => ?_⟩
          cases he
          refine ⟨⟨L', Cover.of_frozen hct.2.1 hct.2.2 hcov, ?_⟩,
            fun a ha => Live.of_steady hct (hl0 a ha)⟩
          have := hct.1
          show _ ≤ b + f.checkpoint.refund + (v.setCode _ _).refund
          omega
      · rename_i reason u hu
        cases h
        unfold depositCode at hu
        cases hd : chargeDeposit f.message.context.block.rules output
            (t.recordTouch f.message.context.block.rules true f.message.context.recipient) with
        | ok v => rw [hd] at hu; cases hu
        | error x =>
          rw [hd] at hu
          cases hu
          have hw := chargeDeposit_walk f.message.context.block.rules output
            (t.recordTouch f.message.context.block.rules true f.message.context.recipient)
          rw [hd] at hw
          have hv : Steady t u := (Steady.of_eq rfl rfl rfl).trans hw
          exact ⟨fun a ha => hv.2.1 a (hc0 a ha), fun _ _ _ _ _ _ he => by cases he⟩

/-- A frame that finishes at entry from `start` (a precompile) settles with what a settled run
gives, at the offset `c` less the checkpoint's refund. -/
theorem enterWith_done_post {f : Frame} {start : Frame.State} {res : Frame.Result} {c : Int}
    {L : List (Address × U256)}
    (hcov : Cover f.message.context.tx.originalState f.checkpoint.state
      f.checkpoint.createdAccounts L)
    (hbud : (f.message.context.block.rules.gas.sstoreClearsSchedule : Int) * L.length ≤
      c + start.refund)
    (hl : ChildLive f) (h : enterWith f start = .done (.ok res)) :
    ResultPost f.message.context.tx.originalState
      (f.message.context.block.rules.gas.sstoreClearsSchedule : Int) (c - f.checkpoint.refund)
      f.checkpoint res := by
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at h
  · cases h
  · rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at h
    · cases h
    · split at h
      · obtain ⟨hg, hi, hrc⟩ := entered_invariant hcov hbud hl ht
        set cr := Frame.entered f start world
        cases hp : runPrecompile cr address with
        | error x => rw [hp] at h; cases h
        | ok e =>
          rw [hp] at h
          have h' : settle f e = .ok res := Frame.Entry.done.inj h
          refine settle_post hg hrc ?_ h'
          rw [Int.sub_add_cancel]
          have hcalm : Steady cr.state e.state ∧
              ∀ out t, e = .finished out t → ∃ m, t = cr.state.withMachine m := by
            unfold runPrecompile Frame.Exit.ofPrecompileResult at hp
            split at hp
            · cases hp; exact ⟨Steady.of_eq rfl rfl rfl, fun _ _ he => by cases he; exact ⟨_, rfl⟩⟩
            · dsimp only at hp
              split at hp <;> cases hp
              all_goals exact ⟨Steady.of_eq rfl rfl rfl, fun _ _ he => by cases he⟩
          refine ⟨hcalm.1.2.1, fun out t he => ?_⟩
          obtain ⟨m, rfl⟩ := hcalm.2 out t he
          exact ⟨⟨L, hi.cover, hi.budget⟩, fun a ha => ha⟩
      · cases h

/-- A spawned child that finishes at entry (a precompile) gives its caller what a settled run
does. -/
theorem enter_done_post {f : Frame} {res : Frame.Result} {b : Int} {L : List (Address × U256)}
    (hcov : Cover f.message.context.tx.originalState f.checkpoint.state
      f.checkpoint.createdAccounts L)
    (hbud : (f.message.context.block.rules.gas.sstoreClearsSchedule : Int) * L.length ≤
      b + f.checkpoint.refund)
    (hl : ChildLive f) (h : enter f = .done (.ok res)) :
    ResultPost f.message.context.tx.originalState
      (f.message.context.block.rules.gas.sstoreClearsSchedule : Int) b f.checkpoint res := by
  have := enterWith_done_post (start := f.startState) (c := b + f.checkpoint.refund) hcov
    (by show _ ≤ b + f.checkpoint.refund + 0; omega) hl h
  rwa [Int.add_sub_cancel] at this

/-! ### Spawning a child -/

/-- A spawning step hands its child a covered checkpoint within the caller's budget, under the
caller's transaction and block, with a live start. -/
theorem spawn_invariant {b : Int} {L : List (Address × U256)} {r : Frame.Running} {child : Frame}
    {p : Pending} {pc : Nat} (hi : Invariant b L r) (h : step r = .ok (.spawn child p pc)) :
    Steady r.state child.checkpoint ∧
      Cover r.context.tx.originalState child.checkpoint.state child.checkpoint.createdAccounts L ∧
      (r.context.block.rules.gas.sstoreClearsSchedule : Int) * L.length ≤
        b + child.checkpoint.refund ∧
      ChildLive child ∧ child.message.context.tx = r.context.tx ∧
      child.message.context.block = r.context.block := by
  have hp : StepPost r (.spawn child p pc) := step_post h
  obtain ⟨hc, hsl⟩ := hp
  obtain ⟨x, hx⟩ := step_spawn_message h
  obtain ⟨hblk, htx⟩ := MessageOp.step_spawn_context hx
  refine ⟨hc, Cover.of_frozen hc.2.1 hc.2.2 hi.cover,
    Int.le_trans hi.budget (Int.add_le_add_left hc.1 b), ?_, htx, hblk⟩
  rcases hsl with hk | hrcp | hz | hl
  · exact .inl hk
  · rcases hi.live with h0 | hl
    · rw [step_of_code_size_eq_zero h0] at h; cases h
    · exact .inr (.inr (hrcp ▸ Live.of_steady hc hl))
  · exact .inr (.inl hz)
  · exact .inr (.inr hl)

/-! ### Over a run -/

theorem resumeCaller_ok {rules : ForkRules} {child : Frame} {p : Pending}
    {result : Except Fault Frame.Result} {state : Frame.State}
    (h : resumeCaller rules child p result = .ok state) :
    ∃ res, result = .ok res ∧ resume rules p child.checkpoint res = .ok (.ok state) := by
  cases result with
  | error f => cases h
  | ok res =>
    refine ⟨res, rfl, ?_⟩
    simp only [resumeCaller] at h
    split at h
    · cases h
    · cases h
    · rename_i hr; cases h; exact hr

theorem resume_halt {rules : ForkRules} {p : Pending} {cp : Frame.State} {res : Frame.Result}
    {reason : ExceptionalHalt} {st : Frame.State}
    (h : resume rules p cp res = .ok (.error (reason, st))) :
    st.createdAccounts = res.trail.createdAccounts := by
  unfold resume at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals simp only [Except.ok.injEq, reduceCtorEq, Except.error.injEq, Prod.mk.injEq] at h
  all_goals first | (obtain ⟨_, rfl⟩ := h; rfl) | skip

theorem resumeCaller_end {rules : ForkRules} {child : Frame} {p : Pending}
    {result : Except Fault Frame.Result} {out : Frame.Exit}
    (h : resumeCaller rules child p result = .error (.ok out)) :
    ∃ res reason st, result = .ok res ∧ out = .halted reason st ∧
      st.createdAccounts = res.trail.createdAccounts := by
  cases result with
  | error f => cases h
  | ok res =>
    simp only [resumeCaller] at h
    split at h
    · cases h
    · rename_i reason st hr; cases h; exact ⟨res, reason, st, rfl, rfl, resume_halt hr⟩
    · cases h

/-- The caller after a child returns keeps its invariant. -/
private theorem after_child {b : Int} {L : List (Address × U256)} {r : Frame.Running}
    {child : Frame} {p : Pending} {pc : Nat} {res : Frame.Result} {state : Frame.State}
    (hi : Invariant b L r) (h : step r = .ok (.spawn child p pc))
    (hres : ResultPost r.context.tx.originalState
      (r.context.block.rules.gas.sstoreClearsSchedule : Int) b child.checkpoint res)
    (hr : resume r.context.block.rules p child.checkpoint res = .ok (.ok state)) :
    Grow r.state state ∧ ∃ L', Invariant b L' ⟨pc, r.context, state⟩ := by
  obtain ⟨hc, hcov, hbud, _, _, _⟩ := spawn_invariant hi h
  obtain ⟨hg, L', hcov', hbud'⟩ := resume_invariant hcov hbud hres hr
  have hgr : Grow r.state state := hc.grow.trans hg
  refine ⟨hgr, L', ⟨hcov', hbud', ?_⟩⟩
  exact hi.live.imp_right (hgr.2 _)

/-- Every finished run of a frame that starts with the invariant ends covered within its offset. -/
theorem run_post {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    ∀ out, e = .exit (.ok out) → ∀ b L, Invariant b L r →
      RunPost r.context.tx.originalState (r.context.block.rules.gas.sstoreClearsSchedule : Int) b
        r out := by
  induction t with
  | stop r => intro out he; cases he
  | halt hs =>
    rename_i r out'
    intro out he b L hi
    cases he
    have hp : StepPost r (.exit out) := step_post (by rw [hs]; rfl)
    refine ⟨hp.1, fun o t het => ?_⟩
    have hc := hp.2 o t het
    exact ⟨⟨L, Cover.of_frozen hc.2.1 hc.2.2 hi.cover,
      Int.le_trans hi.budget (Int.add_le_add_left hc.1 b)⟩, fun a ha => Live.of_steady hc ha⟩
  | next hs rest ih =>
    intro out he b L hi
    obtain ⟨hg, L', hi'⟩ := next_invariant hi (Fork.ruleSet_sload_le _) hs
    have hpost := ih out he b L' hi'
    exact ⟨fun a ha => hpost.1 a (hg.1 a ha), fun o t het =>
      ⟨(hpost.2 o t het).1, fun a ha => (hpost.2 o t het).2 a (hg.2 a ha)⟩⟩
  | callDone hs he hr rest ih =>
    rename_i r child pending pc result state e'
    intro out het b L hi
    obtain ⟨_, hcov, hbud, hl, htx, hblk⟩ := spawn_invariant hi hs
    obtain ⟨res, rfl, hres⟩ := resumeCaller_ok hr
    have hpost := enter_done_post (b := b) (by rw [htx]; exact hcov)
      (by rw [hblk]; exact hbud) hl he
    rw [htx, hblk] at hpost
    obtain ⟨hg, L', hi'⟩ := after_child hi hs hpost hres
    have hrun := ih out het b L' hi'
    exact ⟨fun a ha => hrun.1 a (hg.1 a ha), fun o t het =>
      ⟨(hrun.2 o t het).1, fun a ha => (hrun.2 o t het).2 a (hg.2 a ha)⟩⟩
  | callRan hs he child hr rest ihc ih =>
    rename_i r chld pending pc cr raw state e'
    intro out het b L hi
    obtain ⟨_, hcov, hbud, hl, htx, hblk⟩ := spawn_invariant hi hs
    obtain ⟨res, hraw, hres⟩ := resumeCaller_ok hr
    obtain ⟨hgc, hic, hrc, hctx⟩ := enter_run_invariant (b := b) (by rw [htx]; exact hcov)
      (by rw [hblk]; exact hbud) hl he
    cases raw with
    | error f => cases hraw
    | ok ex =>
      have hset : settle chld ex = .ok res := hraw
      have hcp := ihc ex rfl _ L hic
      rw [hctx, htx, hblk] at hcp
      have hpost := settle_post hgc hrc hcp hset
      obtain ⟨hg, L', hi'⟩ := after_child hi hs hpost hres
      have hrun := ih out het b L' hi'
      exact ⟨fun a ha => hrun.1 a (hg.1 a ha), fun o t het =>
        ⟨(hrun.2 o t het).1, fun a ha => (hrun.2 o t het).2 a (hg.2 a ha)⟩⟩
  | callDoneEnd hs he hr =>
    rename_i r child pending pc result out'
    intro out het b L hi
    cases het
    obtain ⟨hc, hcov, hbud, hl, htx, hblk⟩ := spawn_invariant hi hs
    obtain ⟨res, reason, st, rfl, rfl, hcr⟩ := resumeCaller_end hr
    have hpost := enter_done_post (b := b) (by rw [htx]; exact hcov)
      (by rw [hblk]; exact hbud) hl he
    refine ⟨fun a ha => ?_, fun o t het => by cases het⟩
    show a ∈ st.createdAccounts
    rw [hcr]; exact hpost.1 a (hc.2.1 a ha)
  | callRanEnd hs he child hr ihc =>
    rename_i r chld pending pc cr raw out'
    intro out het b L hi
    cases het
    obtain ⟨hc, hcov, hbud, hl, htx, hblk⟩ := spawn_invariant hi hs
    obtain ⟨res, reason, st, hraw, rfl, hcr⟩ := resumeCaller_end hr
    obtain ⟨hgc, hic, hrc, hctx⟩ := enter_run_invariant (b := b) (by rw [htx]; exact hcov)
      (by rw [hblk]; exact hbud) hl he
    cases raw with
    | error f => cases hraw
    | ok ex =>
      have hset : settle chld ex = .ok res := hraw
      have hcp := ihc ex rfl _ L hic
      rw [hctx, htx, hblk] at hcp
      have hpost := settle_post hgc hrc hcp hset
      refine ⟨fun a ha => ?_, fun o t het => by cases het⟩
      show a ∈ st.createdAccounts
      rw [hcr]; exact hpost.1 a (hc.2.1 a ha)

/-! ### The refund counter -/

/-- A successful run of a frame entered with the invariant ends with a refund counter that, with
its offset, pays for every slot it covers; with offset zero it is non-negative. -/
theorem run_refund_nonnegative {r : Frame.Running} {out : Frame.Exit} {L}
    (t : Frame.Run r (.exit (.ok out))) (hi : Invariant 0 L r) :
    ∀ output s, out = .finished output s → 0 ≤ s.refund := by
  intro output s he
  obtain ⟨⟨L', _, hb⟩, _⟩ := (run_post t out rfl 0 L hi).2 output s he
  have h0 : (0 : Int) ≤ (r.context.block.rules.gas.sstoreClearsSchedule : Int) * L'.length :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  omega

/-- A top-level frame whose checkpoint has a non-negative refund, covers its cleared slots with
no slot at all and has a live recipient settles every success with a non-negative refund
counter. -/
theorem runTop_refund_nonnegative {f : Frame} {output gasLeft stateGas world sub trail}
    (hcov : Cover f.message.context.tx.originalState f.checkpoint.state
      f.checkpoint.createdAccounts [])
    (hr : 0 ≤ f.checkpoint.refund) (hl : ChildLive f)
    (h : f.runTop = .ok (.success output gasLeft stateGas world sub trail)) :
    0 ≤ sub.refund := by
  have hbud : (f.message.context.block.rules.gas.sstoreClearsSchedule : Int) *
      ([] : List (Address × U256)).length ≤ 0 + f.checkpoint.refund := by
    simp only [List.length_nil, Int.natCast_zero, Int.mul_zero]; omega
  have hres : ResultPost f.message.context.tx.originalState
      (f.message.context.block.rules.gas.sstoreClearsSchedule : Int) (0 - f.checkpoint.refund)
      f.checkpoint (.success output gasLeft stateGas world sub trail) := by
    rw [Frame.runTop_eq] at h
    split at h
    · rename_i result he
      subst h
      exact enterWith_done_post hcov hbud hl he
    · rename_i cr he
      obtain ⟨hg, hi, hrc, hctx⟩ := enterWith_run_invariant hcov hbud hl he
      cases hrun : Frame.run cr with
      | error x => rw [hrun] at h; cases h
      | ok e =>
        rw [hrun] at h
        have t : Frame.Run cr (.exit (.ok e)) := hrun ▸ Frame.Run.canonical cr
        have hp := run_post t e rfl 0 [] hi
        rw [hctx, ← Int.sub_add_cancel 0 f.checkpoint.refund] at hp
        exact settle_post hg hrc hp h
  obtain ⟨⟨L', _, hb⟩, _⟩ := hres.2 _ _ _ _ _ _ rfl
  have h0 : (0 : Int) ≤ (f.message.context.block.rules.gas.sstoreClearsSchedule : Int) *
      L'.length := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  omega

/-- A checkpoint whose storage is the transaction's original storage covers its cleared slots
with no slot at all. -/
theorem Cover.nil_of_storage {o w : State} {C : AddressSet}
    (h : ∀ a, (w.get a).storage = (o.get a).storage) : Cover o w C [] := by
  intro a k _ _ ho hw
  rw [h a] at hw
  exact absurd hw ho

/-- The settled top-level result's refund counter is defined whenever the frame starts on the
transaction's original storage with a non-negative refund and a live recipient. -/
theorem refundCounter_ok {f : Frame} {authorizationRefund : Nat} {result : Frame.Result}
    (hs : ∀ a, (f.checkpoint.state.get a).storage =
      (f.message.context.tx.originalState.get a).storage)
    (hr : 0 ≤ f.checkpoint.refund) (hl : ChildLive f) (h : f.runTop = .ok result) :
    ∃ n, (TopLevel.Result.frame f authorizationRefund result).refundCounter = .ok n := by
  cases result with
  | success output gasLeft stateGas world sub trail =>
    have h0 := runTop_refund_nonnegative (Cover.nil_of_storage hs) hr hl h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    simp only [TopLevel.Result.refundCounter, hn]
    split <;> exact ⟨_, rfl⟩
  | revert => simp only [TopLevel.Result.refundCounter]; split <;> exact ⟨_, rfl⟩
  | halt => simp only [TopLevel.Result.refundCounter]; split <;> exact ⟨_, rfl⟩

end Refund

end Jaune
