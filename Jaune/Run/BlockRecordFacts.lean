import Jaune.Run.BlockRecord
import Jaune.Run.RunBlockFacts
import Jaune.FrameRun.EnteredRoots

/-!
# The record of a block the chain ran: equivalence, determinacy, bridges

For `Block.Run cfg` (goal `jaune-adequacy-and-names-v1`):

- A3 at the block level, both directions: `Block.Run.iff`, a record with a given
  parent, block and post-state exists exactly when `runBlock` returns that
  post-state; `Block.Run.unique`, a record is determined by its parent and block.
- The bridges to today's records (X3): `Block.Run.toKept` and `Block.Run.ofKept`
  with `KeptStep`, their round trips, `Block.Run.exists_toKept_iff` (a `KeptBlock`
  comes from a record exactly when `KeptStep` holds for it, as `KeptHistory.step`
  uses the two), and `keptHistory_runs_iff`, which states a `KeptHistory` over
  records against `runBlocks`.
- A4 for one block: `Block.Run.roots_exec`, `Block.Run.frames_exec` and
  `Block.Run.kept_exec`, with the record as the only premise.
-/

namespace Jaune

/-- A kept block is determined by its fork, parent, block and post: its body run is
the function's. -/
theorem KeptBlock.unique {a b : KeptBlock} (hf : a.fork = b.fork) (hp : a.parent = b.parent)
    (hb : a.block = b.block) (hpost : a.post = b.post) : a = b := by
  obtain ⟨f, p, bl, po, r, e, _⟩ := a
  obtain ⟨f', p', bl', po', r', e', _⟩ := b
  dsimp only at hf hp hb hpost
  subst hf hp hb hpost
  cases Except.ok.inj (e.symm.trans e')
  rfl

namespace Block.Run

variable {cfg : ChainConfig}

/-! ## Reading the record -/

theorem forkAt_eq (r : Block.Run cfg) :
    cfg.forkAt r.block.header.number r.block.header.timestamp = .ok r.fork :=
  BlockChain.forkAt_selectedFork r.ran

theorem run_eq (r : Block.Run cfg) : Block.runBodyRecorded r.fork r.parent r.block = .ok r.body :=
  r.body_eq

/-- The body run records the record's fork, parent and block. -/
theorem body_eq_fields (r : Block.Run cfg) :
    r.body.fork = r.fork ∧ r.body.parent = r.parent ∧ r.body.block = r.block :=
  Block.runBodyRecorded_eq r.run_eq

/-- The body run's final prefix carries the post-state. -/
theorem post_state (r : Block.Run cfg) : r.body.final.state = r.post.state := by
  obtain ⟨_, fork, hf, hs⟩ := BlockChain.runBlock_eq_ok_iff.mp r.ran
  obtain ⟨run, hrun, hfinal⟩ := Block.exists_runBodyRecorded (stateTransitionScheduledTyped_eq_ok_iff.mp hs)
  have hb := r.body_eq
  rw [BlockChain.selectedFork_eq r.ran hf] at hb
  rw [Except.ok.inj (hb.symm.trans hrun)]
  exact hfinal

/-- The record's step, in today's vocabulary. -/
theorem toKeptStep (r : Block.Run cfg) : KeptStep cfg r.fork r.parent r.block r.post :=
  keptStep_iff_runBlock.mpr ⟨r.forkAt_eq, r.ran⟩

theorem gasLimit_lt (r : Block.Run cfg) : r.block.header.gasLimit < 2 ^ 63 := by
  obtain ⟨_, _, header, _⟩ := BlockChain.runBlock_eq_ok r.ran
  exact validateHeader_gasLimit_lt header

/-- The record's block is strictly later than its parent's tip. -/
theorem timestamp_lt (r : Block.Run cfg) {tip : Block} (htip : r.parent.window.getLast? = some tip) :
    tip.header.timestamp < r.block.header.timestamp :=
  BlockChain.runBlock_timestamp_lt htip r.ran

/-! ## A3 at the block level -/

/-- A successful block run has a body run under the fork the schedule selected. -/
theorem exists_body {parent post : BlockChain} {block : Block}
    (h : BlockChain.runBlock cfg parent block = .ok post) :
    ∃ body, Block.runBodyRecorded (BlockChain.selectedFork h) parent block = .ok body := by
  obtain ⟨_, fork, hf, hs⟩ := BlockChain.runBlock_eq_ok_iff.mp h
  obtain ⟨run, hrun, _⟩ := Block.exists_runBodyRecorded (stateTransitionScheduledTyped_eq_ok_iff.mp hs)
  exact ⟨run, by rw [BlockChain.selectedFork_eq h hf]; exact hrun⟩

/-- Recover the body record of an accepted block by running the recording function. -/
def ofRunBlock {parent post : BlockChain} {block : Block}
    (accepted : BlockChain.runBlock cfg parent block = .ok post) :
    {r : Block.Run cfg // r.parent = parent ∧ r.block = block ∧ r.post = post} :=
  match recorded : Block.runBodyRecorded (BlockChain.selectedFork accepted) parent block with
  | .ok body => ⟨⟨parent, block, post, body, accepted, recorded⟩, rfl, rfl, rfl⟩
  | .error _ => False.elim (by
    obtain ⟨body, ok⟩ := exists_body accepted
    rw [recorded] at ok
    cases ok)

/-- Every accepted block has a corresponding recorded run. -/
theorem of_runBlock {parent post : BlockChain} {block : Block}
    (accepted : BlockChain.runBlock cfg parent block = .ok post) :
    ∃ r : Block.Run cfg, r.parent = parent ∧ r.block = block ∧ r.post = post :=
  ⟨(ofRunBlock accepted).val, (ofRunBlock accepted).property⟩

/-- A3, block level, both directions: a record of a block the chain ran from `parent`
to `post` exists exactly when the block function returns `post`. -/
theorem iff {parent post : BlockChain} {block : Block} :
    (∃ r : Block.Run cfg, r.parent = parent ∧ r.block = block ∧ r.post = post) ↔
      BlockChain.runBlock cfg parent block = .ok post := by
  constructor
  · rintro ⟨r, rfl, rfl, rfl⟩
    exact r.ran
  · exact of_runBlock

/-- A3 determinacy, block level: a record is determined by its parent and block. -/
theorem unique {r r' : Block.Run cfg} (hp : r.parent = r'.parent) (hb : r.block = r'.block) :
    r = r' := by
  obtain ⟨p, b, post, body, ran, be⟩ := r
  obtain ⟨p', b', post', body', ran', be'⟩ := r'
  dsimp only at hp hb
  subst hp hb
  cases Except.ok.inj (ran.symm.trans ran')
  cases Except.ok.inj (be.symm.trans be')
  rfl

/-! ## Bridges to `KeptBlock` and `KeptStep` (X3) -/

/-- Today's kept block of a record. -/
def toKept (r : Block.Run cfg) : KeptBlock :=
  ⟨r.fork, r.parent, r.block, r.post, r.body, r.body_eq, r.post_state⟩

/-- The record of a kept block with its kept step. -/
def ofKept (k : KeptBlock) (h : KeptStep cfg k.fork k.parent k.block k.post) : Block.Run cfg where
  parent := k.parent
  block := k.block
  post := k.post
  body := k.run
  ran := (keptStep_iff_runBlock.mp h).2
  body_eq := by
    rw [BlockChain.selectedFork_eq _ h.forkAt]
    exact k.executed

@[simp] theorem toKept_fork (r : Block.Run cfg) : r.toKept.fork = r.fork := rfl
@[simp] theorem toKept_parent (r : Block.Run cfg) : r.toKept.parent = r.parent := rfl
@[simp] theorem toKept_block (r : Block.Run cfg) : r.toKept.block = r.block := rfl
@[simp] theorem toKept_post (r : Block.Run cfg) : r.toKept.post = r.post := rfl
@[simp] theorem toKept_run (r : Block.Run cfg) : r.toKept.run = r.body := rfl

@[simp] theorem ofKept_parent (k : KeptBlock) (h : KeptStep cfg k.fork k.parent k.block k.post) :
    (ofKept k h).parent = k.parent := rfl
@[simp] theorem ofKept_block (k : KeptBlock) (h : KeptStep cfg k.fork k.parent k.block k.post) :
    (ofKept k h).block = k.block := rfl
@[simp] theorem ofKept_post (k : KeptBlock) (h : KeptStep cfg k.fork k.parent k.block k.post) :
    (ofKept k h).post = k.post := rfl
@[simp] theorem ofKept_body (k : KeptBlock) (h : KeptStep cfg k.fork k.parent k.block k.post) :
    (ofKept k h).body = k.run := rfl

theorem ofKept_fork (k : KeptBlock) (h : KeptStep cfg k.fork k.parent k.block k.post) :
    (ofKept k h).fork = k.fork :=
  BlockChain.selectedFork_eq _ h.forkAt

@[simp] theorem toKept_ofKept (k : KeptBlock) (h : KeptStep cfg k.fork k.parent k.block k.post) :
    (ofKept k h).toKept = k :=
  KeptBlock.unique (ofKept_fork k h) rfl rfl rfl

@[simp] theorem ofKept_toKept (r : Block.Run cfg) : ofKept r.toKept r.toKeptStep = r :=
  unique rfl rfl

/-- A kept block comes from a record exactly when its kept step holds: the record is
the pair `KeptHistory.step` conjoins. -/
theorem exists_toKept_iff (k : KeptBlock) :
    (∃ r : Block.Run cfg, r.toKept = k) ↔ KeptStep cfg k.fork k.parent k.block k.post := by
  constructor
  · rintro ⟨r, rfl⟩
    exact r.toKeptStep
  · intro h
    exact ⟨ofKept k h, toKept_ofKept k h⟩

/-- The same pair on its indices: a record with a fork, parent, block and post exists
exactly when a kept block and a kept step with them do. -/
theorem exists_iff_kept {fork : Fork} {parent post : BlockChain} {block : Block} :
    (∃ r : Block.Run cfg, r.fork = fork ∧ r.parent = parent ∧ r.block = block ∧ r.post = post) ↔
      (∃ k : KeptBlock, k.fork = fork ∧ k.parent = parent ∧ k.block = block ∧ k.post = post) ∧
        KeptStep cfg fork parent block post := by
  constructor
  · rintro ⟨r, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨r.toKept, rfl, rfl, rfl, rfl⟩, r.toKeptStep⟩
  · rintro ⟨⟨k, rfl, rfl, rfl, rfl⟩, h⟩
    exact ⟨ofKept k h, ofKept_fork k h, rfl, rfl, rfl⟩

/-! ## A4 for one block -/

/-- Every top-level frame a record's body enters is a run of `exec` from its recorded
entry state, and that state is entered; the record is the only premise. -/
theorem roots_run_entered (r : Block.Run cfg) :
    ∀ root ∈ r.body.roots, Frame.run root.running = root.outcome ∧ root.running.Entered :=
  fun root hr => ⟨(Frame.run_iff _ _).mp ⟨root.run⟩,
    Block.BodyRecord.roots_entered r.run_eq r.gasLimit_lt root hr⟩

/-- Every frame inside a top-level frame of a record's body is a run of `exec` from its
recorded entry state, and that state is entered. -/
theorem frames_run_entered (r : Block.Run cfg) {root : Root} (hr : root ∈ r.body.roots) :
    ∀ n ∈ root.run.frames, Frame.run n.start = n.exit ∧ n.start.Entered :=
  fun n hn => ⟨(Frame.run_iff _ _).mp ⟨n.run⟩,
    Frame.Run.frames_entered root.run (r.roots_run_entered root hr).2 hn⟩

/-- Every kept frame of a record's body is a run of `exec` from its recorded start. -/
theorem kept_run_eq (r : Block.Run cfg) : ∀ k ∈ r.body.frames, Frame.run k.node.start = k.node.exit :=
  fun k _ => (Frame.run_iff _ _).mp ⟨k.node.run⟩

end Block.Run

/-! ## Kept histories over records -/

/-- Every kept history's blocks come from records. -/
theorem IsHistory.exists_runs {cfg : ChainConfig} {start now : BlockChain}
    {blocks : List KeptBlock} (h : IsHistory cfg start blocks now) :
    ∃ runs : List (Block.Run cfg), runs.map Block.Run.toKept = blocks := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @step blocks last _ checked ih =>
    obtain ⟨runs, hruns⟩ := ih
    exact ⟨runs ++ [Block.Run.ofKept last checked], by simp [hruns]⟩

/-- A kept history extends by a record whose parent is its head. -/
theorem IsHistory.step_run {cfg : ChainConfig} {start : BlockChain}
    {blocks : List KeptBlock} {r : Block.Run cfg} (h : IsHistory cfg start blocks r.parent) :
    IsHistory cfg start (blocks ++ [r.toKept]) r.post :=
  .step h r.toKeptStep

/-- A kept history is a successful fold of the block function over its blocks. -/
theorem IsHistory.runBlocks_eq {cfg : ChainConfig} {start now : BlockChain}
    {blocks : List KeptBlock} (h : IsHistory cfg start blocks now) :
    BlockChain.runBlocks cfg start (blocks.map KeptBlock.block) = .ok now := by
  induction h with
  | refl => rfl
  | @step blocks last _ checked ih =>
    rw [List.map_append, List.map_singleton]
    exact BlockChain.runBlocks_concat_eq_ok_iff.mpr ⟨_, ih, (keptStep_iff_runBlock.mp checked).2⟩

/-- A kept history over records exists for a list of blocks exactly when the block
function's fold succeeds on them: the form `IsHistory`'s index swap is stated against. -/
theorem keptHistory_runs_iff {cfg : ChainConfig} {start now : BlockChain} {blocks : List Block} :
    (∃ runs : List (Block.Run cfg), runs.map Block.Run.block = blocks ∧
        IsHistory cfg start (runs.map Block.Run.toKept) now) ↔
      BlockChain.runBlocks cfg start blocks = .ok now := by
  constructor
  · rintro ⟨runs, rfl, h⟩
    simpa [List.map_map, Function.comp_def] using h.runBlocks_eq
  · intro accepted
    obtain ⟨suffix, hs, h⟩ := IsHistory.of_fold (advance := BlockChain.runBlock cfg)
      (fun hn => ⟨_, keptStep_iff_runBlock.mpr ⟨BlockChain.forkAt_selectedFork hn, hn⟩⟩)
      .refl blocks accepted
    rw [List.nil_append] at h
    obtain ⟨runs, rfl⟩ := h.exists_runs
    refine ⟨runs, ?_, h⟩
    simpa [List.map_map, Function.comp_def] using hs

end Jaune
