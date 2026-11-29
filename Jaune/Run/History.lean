import Jaune.Run.BlockRecordFacts
import Jaune.FrameRun.CallsHistory

/-! # Configured histories of recorded block runs -/

namespace Jaune

namespace Block.Run

/-- The records in a history link the start state to the final state. -/
inductive IsHistory (cfg : ChainConfig) (start : BlockChain) : List (Block.Run cfg) → BlockChain → Prop
  | refl : IsHistory cfg start [] start
  | step {runs : List (Block.Run cfg)} {last : Block.Run cfg} :
      IsHistory cfg start runs last.parent → IsHistory cfg start (runs ++ [last]) last.post

namespace IsHistory

theorem toKept {cfg : ChainConfig} {start now : BlockChain} {runs : List (Block.Run cfg)}
    (h : IsHistory cfg start runs now) : Jaune.IsHistory cfg start (runs.map Block.Run.toKept) now := by
  induction h with
  | refl => exact .refl
  | @step runs last _ prior =>
    simpa only [List.map_append, List.map_singleton] using Jaune.IsHistory.step_run (r := last) prior

private theorem exists_ofKept {cfg : ChainConfig} {start now : BlockChain} {blocks : List KeptBlock}
    (h : Jaune.IsHistory cfg start blocks now) :
    ∃ runs, runs.map Block.Run.toKept = blocks ∧ IsHistory cfg start runs now := by
  induction h with
  | refl => exact ⟨[], rfl, .refl⟩
  | @step blocks last _ checked ih =>
    obtain ⟨runs, mapEq, linked⟩ := ih
    let record := Block.Run.ofKept last checked
    refine ⟨runs ++ [record], ?_, .step linked⟩
    simp only [List.map_append, List.map_singleton, mapEq, record, Block.Run.toKept_ofKept]

/-- The legacy and recorded histories agree on the mapped list of records. -/
theorem toKept_iff {cfg : ChainConfig} {start now : BlockChain} {runs : List (Block.Run cfg)} :
    Jaune.IsHistory cfg start (runs.map Block.Run.toKept) now ↔ IsHistory cfg start runs now := by
  constructor
  · intro h
    obtain ⟨records, mapEq, linked⟩ := exists_ofKept h
    have eq := (List.map_inj_right (fun a b e => Block.Run.unique
      (congrArg KeptBlock.parent e) (congrArg KeptBlock.block e))).mp mapEq
    rwa [eq] at linked
  · exact toKept

/-- Every history is a successful fold of the fixture block function. -/
theorem runBlocks_eq {cfg : ChainConfig} {start now : BlockChain} {runs : List (Block.Run cfg)}
    (h : IsHistory cfg start runs now) : BlockChain.runBlocks cfg start (runs.map Block.Run.block) = .ok now := by
  induction h with
  | refl => rfl
  | @step runs last _ ih =>
    rw [List.map_append, List.map_singleton]
    exact BlockChain.runBlocks_concat_eq_ok_iff.mpr ⟨last.parent, ih, last.ran⟩

private theorem prepend {cfg : ChainConfig} {start now : BlockChain} {runs : List (Block.Run cfg)}
    (h : IsHistory cfg start runs now) {first : Block.Run cfg} (link : first.post = start) :
    IsHistory cfg first.parent (first :: runs) now := by
  subst start
  induction h with
  | refl => exact .step .refl
  | @step runs last _ ih =>
    change IsHistory cfg first.parent ((first :: runs) ++ [last]) last.post
    exact .step ih

/-- A chain history exists exactly when the fixture block function's fold succeeds. -/
theorem iff {cfg : ChainConfig} {start now : BlockChain} {blocks : List Block} :
    (∃ runs, runs.map Block.Run.block = blocks ∧ IsHistory cfg start runs now) ↔
      BlockChain.runBlocks cfg start blocks = .ok now := by
  constructor
  · rintro ⟨runs, rfl, linked⟩
    exact linked.runBlocks_eq
  · induction blocks generalizing start with
    | nil =>
      intro h
      rw [BlockChain.runBlocks_nil] at h
      cases h
      exact ⟨[], rfl, .refl⟩
    | cons block blocks ih =>
      intro h
      rw [BlockChain.runBlocks_cons] at h
      obtain ⟨next, head, tail⟩ := Except.bind_eq_ok h
      obtain ⟨run, rfl, rfl, rfl⟩ := Block.Run.iff.mpr head
      obtain ⟨runs, mapEq, linked⟩ := ih (start := run.post) tail
      exact ⟨run :: runs, congrArg (List.cons run.block) mapEq, linked.prepend rfl⟩

/-- The input blocks determine the history's records and final state. -/
theorem unique {cfg : ChainConfig} {start now : BlockChain} {runs : List (Block.Run cfg)}
    (h : IsHistory cfg start runs now) :
    ∀ {runs' now'}, IsHistory cfg start runs' now' → runs.map Block.Run.block = runs'.map Block.Run.block →
      runs = runs' ∧ now = now' := by
  induction h with
  | refl =>
    intro runs' now' h' eq
    cases h' with
    | refl => exact ⟨rfl, rfl⟩
    | step => simp at eq
  | @step runs last _ ih =>
    intro runs' now' h' eq
    cases h' with
    | refl => simp at eq
    | @step earlier last' prior =>
      rw [List.map_append, List.map_append] at eq
      obtain ⟨prefixBlocks, lastBlock⟩ := List.append_inj' eq rfl
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at lastBlock
      obtain ⟨prefixEq, parentEq⟩ := ih prior prefixBlocks
      have lastEq := Block.Run.unique parentEq lastBlock
      exact ⟨by rw [prefixEq, lastEq], congrArg Block.Run.post lastEq⟩

private theorem timestamp_bounds {cfg : ChainConfig} {start now : BlockChain} {tip : Block}
    {runs : List (Block.Run cfg)} (h : IsHistory cfg start runs now) (htip : start.window.getLast? = some tip) :
    (∃ currentTip, now.window.getLast? = some currentTip ∧ tip.header.timestamp ≤ currentTip.header.timestamp) ∧
      (∀ r ∈ runs, tip.header.timestamp ≤ r.block.header.timestamp) := by
  induction h with
  | refl => exact ⟨⟨tip, htip, le_refl _⟩, by simp⟩
  | @step runs last _ ih =>
    obtain ⟨⟨previous, hprevious, bound⟩, earlier⟩ := ih
    have nextBound := le_trans bound (le_of_lt (last.timestamp_lt hprevious))
    refine ⟨⟨last.block, ?_, nextBound⟩, ?_⟩
    · obtain ⟨_, _, _, window, _⟩ := BlockChain.runBlock_eq_ok last.ran
      rw [window, advanceWindow_getLast?]
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact earlier r hr
      · rw [List.mem_singleton.mp hr]
        exact nextBound

/-- Every later block has a timestamp at least that of the starting tip. -/
theorem timestamp_le {cfg : ChainConfig} {start now : BlockChain} {tip : Block}
    {runs : List (Block.Run cfg)} (h : IsHistory cfg start runs now) (htip : start.window.getLast? = some tip) :
    ∀ r ∈ runs, tip.header.timestamp ≤ r.block.header.timestamp :=
  (timestamp_bounds h htip).2

end IsHistory
end Block.Run

/-- A history of blocks run under its recorded chain configuration. -/
structure History where
  cfg : ChainConfig
  start : BlockChain
  runs : List (Block.Run cfg)
  now : BlockChain
  isHistory : Block.Run.IsHistory cfg start runs now

namespace History

/-- The empty history starts at the supplied state. -/
def empty (cfg : ChainConfig) (start : BlockChain) : History :=
  ⟨cfg, start, [], start, .refl⟩

/-- Run one more block and retain its record in the history. -/
def extend (hist : History) (block : Block) : Except BlockChain.RunError History :=
  match accepted : BlockChain.runBlock hist.cfg hist.now block with
  | .error err => .error err
  | .ok post =>
    let run := Block.Run.ofRunBlock accepted
    .ok ⟨hist.cfg, hist.start, hist.runs ++ [run.val], run.val.post,
      .step (last := run.val) (by rw [run.property.1]; exact hist.isHistory)⟩

theorem extend_map_now (hist : History) (block : Block) :
    (hist.extend block).map History.now = BlockChain.runBlock hist.cfg hist.now block := by
  unfold extend
  split
  · rename_i err rejected
    exact rejected.symm
  · rename_i post accepted
    trans Except.ok post
    · change Except.ok (Block.Run.ofRunBlock accepted).val.post = Except.ok post
      rw [(Block.Run.ofRunBlock accepted).property.2.2]
    · exact accepted.symm

def roots (hist : History) : List Root := hist.runs.flatMap fun r => r.body.roots

def frames (hist : History) : List Frame.Run.Kept := hist.runs.flatMap fun r => r.body.frames

def calls (hist : History) : List Frame.Run.Call := hist.runs.flatMap fun r => r.body.calls

def keptCalls (hist : History) : List Frame.Run.Call := hist.runs.flatMap fun r => r.body.keptCalls

/-- An extension appends the new block's roots, frames, calls and kept calls in order. -/
theorem extend_views {hist next : History} {block : Block} (extended : hist.extend block = .ok next) :
    ∃ r : Block.Run hist.cfg, r.block = block ∧
      next.roots = hist.roots ++ r.body.roots ∧
      next.frames = hist.frames ++ r.body.frames ∧
      next.calls = hist.calls ++ r.body.calls ∧
      next.keptCalls = hist.keptCalls ++ r.body.keptCalls := by
  unfold extend at extended
  split at extended
  · cases extended
  · rename_i post accepted
    cases extended
    refine ⟨(Block.Run.ofRunBlock accepted).val, (Block.Run.ofRunBlock accepted).property.2.1, ?_⟩
    simp only [roots, frames, calls, keptCalls, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, and_self]

theorem frames_toKept (hist : History) : Jaune.IsHistory.frames (hist.runs.map Block.Run.toKept) = hist.frames := by
  rw [Jaune.IsHistory.frames, List.flatMap_map]
  rfl

theorem calls_toKept (hist : History) : Jaune.IsHistory.calls (hist.runs.map Block.Run.toKept) = hist.calls := by
  rw [Jaune.IsHistory.calls, List.flatMap_map]
  rfl

theorem keptCalls_toKept (hist : History) :
    Jaune.IsHistory.keptCalls (hist.runs.map Block.Run.toKept) = hist.keptCalls := by
  rw [Jaune.IsHistory.keptCalls, List.flatMap_map]
  rfl

theorem iff {cfg : ChainConfig} {start now : BlockChain} {blocks : List Block} :
    (∃ hist : History, hist.cfg = cfg ∧ hist.start = start ∧ hist.now = now ∧
      hist.runs.map (fun r => r.block) = blocks) ↔ BlockChain.runBlocks cfg start blocks = .ok now := by
  constructor
  · rintro ⟨⟨_, _, runs, _, linked⟩, rfl, rfl, rfl, mapEq⟩
    rw [← mapEq]
    exact linked.runBlocks_eq
  · intro ran
    obtain ⟨runs, mapEq, linked⟩ := Block.Run.IsHistory.iff.mpr ran
    exact ⟨⟨cfg, start, runs, now, linked⟩, rfl, rfl, rfl, mapEq⟩

/-- Each entered root is a run of the executable from its recorded entry state. -/
theorem roots_run_entered (hist : History) :
    ∀ root ∈ hist.roots, Frame.run root.running = root.outcome ∧ root.running.Entered := by
  intro root hr
  change root ∈ hist.runs.flatMap (fun r => r.body.roots) at hr
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hr
  exact r.roots_run_entered root hr

/-- Every frame of an entered history root runs from its recorded entry state. -/
theorem frames_run_entered (hist : History) {root : Root} (hr : root ∈ hist.roots) :
    ∀ n ∈ root.run.frames, Frame.run n.start = n.exit ∧ n.start.Entered := by
  change root ∈ hist.runs.flatMap (fun r => r.body.roots) at hr
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hr
  exact r.frames_run_entered hr

end History

end Jaune
