import AxiomAudit
import Main
import Jaune.Run.History
import Jaune.FrameRun.Adequacy

/-!
# From the fixture runner to the execution records

The runner and the semantic records agree at each boundary below. The fixtures
test the executable functions. These statements connect those functions to
the objects used in proofs.
-/

namespace Jaune

/-! ## The fixture evaluator -/

/-- A decoded fixture block with a stored parent is accepted exactly when the
size check passes and the configured block run succeeds. The statement covers
both a fixed-fork fixture and a fixture that selects its fork from a schedule. -/
example {spec : NetworkSpec} {chainId : UInt64}
    {store : ChainStore} {raw : Bytes} {block canon : Block} {hash : U256}
    {parent : CheckedBlockChain} {post : BlockChain} (onChain : store.OnChain chainId)
    (decoded : decodeFixtureBlockBody spec chainId raw = .ok (.ok block))
    (canonical : rlpToBlock block.toRlpItem.toBytes = .ok ⟨canon, hash⟩)
    (stored : store.findParent canon.header.parentHash = .ok parent) :
    (∃ child, (evaluateFixtureBlockObserved spec chainId store raw).outcome = .ok (.inl child) ∧
        child.val = post) ↔
      ∃ fork, (fixtureChainConfig spec chainId).forkAt canon.header.number canon.header.timestamp =
          .ok fork ∧
        checkBlockRlpSize fork.ruleSet.block block.toRlpItem.toBytes.length = .ok () ∧
        BlockChain.runBlock (fixtureChainConfig spec chainId) parent.val canon = .ok post :=
  evaluateFixtureBlockObserved_accepts_iff_of_onChain onChain decoded canonical stored

/-! ## A frame and a block body -/

/-- The step-by-step frame relation gives exactly the executable frame exit. -/
example (start : Frame.Running) (exit : Except Fault Frame.Exit) :
    Nonempty (Frame.Run start (.exit exit)) ↔ Frame.run start = exit :=
  Frame.run_iff start exit

/-- Projecting the settled result of top-level execution preserves entry and settlement. -/
example (frame : Frame) :
    (Frame.runTop frame).map Frame.TopResult.result =
      match enterWith frame frame.checkpoint with
      | .done result => result
      | .run start => Frame.run start >>= settle frame :=
  Frame.runTop_eq frame

/-- The body used for proofs and the streaming body return the same final prefix. -/
example (fork : Fork) (parent : BlockChain) (block : Block) :
    (Block.runBodyRecorded fork parent block).map Block.BodyRecord.final =
      Block.runBody fork parent block :=
  Block.runBodyRecorded_final fork parent block

/-! ## A block and a chain -/

/-- The executable block run succeeds exactly when its block record exists. -/
example {cfg : ChainConfig} {parent post : BlockChain} {block : Block} :
    (∃ r : Block.Run cfg, r.parent = parent ∧ r.block = block ∧ r.post = post) ↔
      BlockChain.runBlock cfg parent block = .ok post :=
  Block.Run.iff

/-- The executable block fold succeeds exactly when its linked records exist. -/
example {cfg : ChainConfig} {start now : BlockChain} {blocks : List Block} :
    (∃ runs, runs.map Block.Run.block = blocks ∧ Block.Run.IsHistory cfg start runs now) ↔
      BlockChain.runBlocks cfg start blocks = .ok now :=
  Block.Run.IsHistory.iff

/-- A fixed start, configuration and input list determine the records and tip. -/
example {cfg : ChainConfig} {start now now' : BlockChain}
    {runs runs' : List (Block.Run cfg)}
    (h : Block.Run.IsHistory cfg start runs now) (h' : Block.Run.IsHistory cfg start runs' now')
    (sameBlocks : runs.map Block.Run.block = runs'.map Block.Run.block) :
    runs = runs' ∧ now = now' :=
  h.unique h' sameBlocks

/-- The same equivalence for the bundled history. -/
example {cfg : ChainConfig} {start now : BlockChain} {blocks : List Block} :
    (∃ hist : History, hist.cfg = cfg ∧ hist.start = start ∧ hist.now = now ∧
      hist.runs.map (fun r => r.block) = blocks) ↔
      BlockChain.runBlocks cfg start blocks = .ok now :=
  History.iff

/-! ## The frames a record contains -/

example {cfg : ChainConfig} (r : Block.Run cfg) :
    ∀ root ∈ r.body.roots, Frame.run root.running = root.outcome ∧ root.running.Entered :=
  r.roots_run_entered

example {cfg : ChainConfig} (r : Block.Run cfg) {root : Root} (hr : root ∈ r.body.roots) :
    ∀ n ∈ root.run.frames, Frame.run n.start = n.exit ∧ n.start.Entered :=
  r.frames_run_entered hr

example (hist : History) :
    ∀ root ∈ hist.roots, Frame.run root.running = root.outcome ∧ root.running.Entered :=
  hist.roots_run_entered

example (hist : History) {root : Root} (hr : root ∈ hist.roots) :
    ∀ n ∈ root.run.frames, Frame.run n.start = n.exit ∧ n.start.Entered :=
  hist.frames_run_entered hr

end Jaune

#expect_axioms evaluateFixtureBlockObserved_accepts_iff_of_onChain [Classical.choice, Quot.sound, propext]
#expect_axioms Jaune.Frame.run_iff [Classical.choice, Quot.sound, propext]
#expect_axioms Jaune.Frame.runTop_eq [Classical.choice, Quot.sound, propext]
#expect_axioms Jaune.Block.runBodyRecorded_final [Classical.choice, Quot.sound, propext]
#expect_axioms Jaune.Block.Run.iff [Classical.choice, Quot.sound, propext]
#expect_axioms Jaune.Block.Run.IsHistory.iff [Classical.choice, Quot.sound, propext]
#expect_axioms Jaune.Block.Run.IsHistory.unique [Classical.choice, Quot.sound, propext]
#expect_axioms Jaune.History.iff [Classical.choice, Quot.sound, propext]
#expect_axioms Jaune.Block.Run.roots_run_entered [Classical.choice, Quot.sound, propext]
#expect_axioms Jaune.Block.Run.frames_run_entered [Classical.choice, Quot.sound, propext]
#expect_axioms Jaune.History.roots_run_entered [Classical.choice, Quot.sound, propext]
#expect_axioms Jaune.History.frames_run_entered [Classical.choice, Quot.sound, propext]
