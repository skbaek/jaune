#!/usr/bin/env python3
"""Rows of goal `jaune-adequacy-and-names-v1` (W0) for scripts/naming-map.json.

Usage:
  adequacy_rows.py DECLS.json [--write-map scripts/naming-map.json] [--batch B --out DELTA.json]

DECLS.json is a list of {name, file, line} objects: the declarations of the tree
the rows are planned against (the W0 inventory read Jaune `c952b7f1`'s `.ilean`
declaration tables, completed by a namespace-tracking source scan for modules
that have none). Every row is derived from a declaration that exists in it, so a
row never names a constant the tree does not declare.

Each row is schema-valid for scripts/check-naming-map.py. Goal-specific columns
are carried in `notes` as `key: value` items separated by `; `:
  goal      jaune-adequacy-and-names-v1
  status    decided | follows | suggested-by-executor (goal section 5.2)
  goal-rule the 5.1 decision or 5.3 rule the name comes from
  batch     the W2 names-only batch that applies it (`W2-…`), or the W3 step that
            introduces it with its bridge (`W3-…`, structural, not applied by the
            planner)
`--write-map` replaces this goal's rows in the map (identified by the goal item)
and keeps every other row byte for byte. `--batch B --out` writes the rows of
one W2 batch as a delta map for `apply-naming-map.py`.
"""
import argparse
import json
import re
import sys
from pathlib import Path

GOAL = 'jaune-adequacy-and-names-v1'


def load(path):
    decls = json.load(open(path))
    by = {}
    for d in decls:
        n = d['name']
        if n.startswith('_private.') or '._' in n or n.startswith('_'):
            continue
        by.setdefault(n, d)
    return by


class Rows:
    def __init__(self, decls):
        self.decls = decls
        self.rows = []
        self.seen = set()

    def where(self, name):
        d = self.decls.get(name)
        return f"{d['file']}:{d['line']}" if d else None

    def add(self, old, new, kind, status, goal_rule, batch, why, rule='4, 7', layer='execution',
            require=True, loc=None):
        if old in self.seen:
            return
        loc = loc or self.where(old)
        if require and loc is None and kind != 'namespace':
            raise SystemExit(f'not declared in the inventory: {old}')
        self.seen.add(old)
        goal_rule = goal_rule.replace('; ', ' + ')
        source = (f"{loc + ': ' if loc else ''}{why} Goal {GOAL} {goal_rule}.")
        notes = f"goal: {GOAL}; status: {status}; goal-rule: {goal_rule}; batch: {batch}"
        self.rows.append(dict(old=old, new=new, kind=kind, layer=layer, rule=rule, source=source,
                              notes=notes))

    def family(self, pattern, repl, status, goal_rule, batch, why, kind='declaration', skip=()):
        """Rename every declared name matching `pattern` (a regex over the full name)."""
        for n in sorted(self.decls):
            if n in skip or n in self.seen:
                continue
            m = re.fullmatch(pattern, n)
            if m:
                self.add(n, m.expand(repl), self.kind_of(n, kind), status, goal_rule, batch, why)

    def kind_of(self, name, default):
        return default


def build(decls):
    R = Rows(decls)
    D, F, S = 'decided', 'follows', 'suggested-by-executor'
    USER = '(user 2026-11-29, master/intent jaune-rename-map-decisions)'

    # ---------------- W2-1: the frame function (N1, decision 3) ----------------
    run_why = ("`exec`/`execute` leave declaration names; lowercase `run` is the executable, terminating "
               "function and `Frame.Run` the relation that mirrors it (5.1 decisions 3, 4).")
    R.add('Jaune.exec', 'Jaune.Frame.run', 'declaration', D, '5.2 row 1; 5.1 d3', 'W2-1', run_why)
    R.add('Jaune.execFueled', 'Jaune.Frame.runFueled', 'declaration', F, '5.2 row 2; 5.3 r2, r3', 'W2-1',
          'The fuel-bounded driver of `Frame.run`; the suffix says how it differs (5.3 rule 3).')
    R.add('Jaune.execFueledCached', 'Jaune.Frame.runFueledCached', 'declaration', F, '5.2 row 2; 5.3 r3',
          'W2-1', 'The compiled cached twin of `Frame.runFueled` (`@[csimp]` substitution).')
    R.add('Jaune.execFueledCachedCore', 'Jaune.Frame.runFueledCachedCore', 'declaration', F,
          '5.2 row 2; 5.3 r3', 'W2-1', 'The cached driver core, beside `Frame.runFueledCached`.')
    R.add('Jaune.execFueledCachedCore_fst', 'Jaune.Frame.runFueledCachedCore_fst', 'declaration', F,
          '5.3 r2, r5', 'W2-1', 'Theorem named for the renamed definition (NAMING rule 7).')
    R.add('Jaune.execFueled_eq_cached', 'Jaune.Frame.runFueled_eq_cached', 'declaration', F, '5.3 r2, r5',
          'W2-1', 'The `@[csimp]` equation, named for the renamed definitions.')
    R.add('Jaune.exec_eq_of_run', 'Jaune.Frame.run_eq_of_runFueled', 'declaration', F, '5.3 r1, r2',
          'W2-1', 'States `Frame.run r = raw` from a run of `Frame.runFueled` with enough fuel; the old '
          '`_of_run` meant `Fueled.run` (Lean core `ExceptT.run`), which the new name spells out.')
    R.family(r'Jaune\.execFueled_(.+)', r'Jaune.Frame.runFueled_\1', F, '5.3 r2, r5', 'W2-1',
             'Theorem about the fuel-bounded driver, named for `Frame.runFueled`.')
    R.family(r'Jaune\.exec_(.+)', r'Jaune.Frame.run_\1', F, '5.3 r2, r5', 'W2-1',
             'Theorem about the total interpreter, named for `Frame.run`.')
    R.add('Jaune.settle_exec_gasLe', 'Jaune.settle_run_gasLe', 'declaration', F, '5.3 r2', 'W2-1',
          'Theorem about `settle` after `Frame.run`.')
    R.add('Jaune.Frame.Returns.of_exec', 'Jaune.Frame.Returns.of_run', 'declaration', F, '5.3 r2', 'W2-1',
          'Builds `Frame.Returns` from a result of `Frame.run`.')
    R.add('Jaune.Frame.Run.exec_iff', 'Jaune.Frame.run_iff', 'declaration', S, '5.2 row 4; Appendix A',
          'W2-1', 'The frame adequacy iff `Nonempty (Frame.Run r (.exit out)) <-> Frame.run r = out`, '
          'stated beside the function it characterises (5.3 rule 5).')
    R.add('Jaune.Frame.Run.exec_of_prefix', 'Jaune.Frame.Run.run_eq_of_prefix', 'declaration', S,
          '5.3 r1, r2', 'W2-1', 'A run prefix `r ~> s` gives `Frame.run r = Frame.run s`.')
    BLOCK_RUN = 'User approval: jaune-block-run-adequacy-names-20261130. '
    R.add('Jaune.Block.Run.roots_exec', 'Jaune.Block.Run.roots_run_entered', 'declaration', D,
          'A4; 5.3 r2', 'W2-1', BLOCK_RUN + 'Each root has the run equation and an entered start.')
    R.add('Jaune.Block.Run.frames_exec', 'Jaune.Block.Run.frames_run_entered', 'declaration', D,
          'A4; 5.3 r2', 'W2-1', BLOCK_RUN + 'Each frame has the run equation and an entered start.')
    R.add('Jaune.Block.Run.kept_exec', 'Jaune.Block.Run.kept_run_eq', 'declaration', D,
          'A4; 5.3 r2', 'W2-1', BLOCK_RUN + 'Each kept frame has the run equation.')
    R.add('Jaune.MessageExecution.runTop_eq_settle_exec_of_enter',
          'Jaune.MessageExecution.runTop_eq_settle_run_of_enter', 'declaration', F, '5.3 r2', 'W2-1',
          'Named for `Frame.run`.')
    R.add('Jaune.RunInvariants.execFueled_invariant', 'Jaune.RunInvariants.runFueled_invariant',
          'declaration', F, '5.3 r2', 'W2-1', 'Named for `Frame.runFueled`.')
    R.add('Jaune.RunInvariants.exec_invariant', 'Jaune.RunInvariants.run_invariant', 'declaration', F,
          '5.3 r2', 'W2-1', 'Named for `Frame.run`.')
    R.add('Jaune.executeBls12PairingInner', 'Jaune.bls12PairingCheckInner', 'declaration', S,
          '5.1 d3; 5.3 r1', 'W2-1', 'The pairing product loop of `Precompile.bls12PairingCheck` '
          '(EELS `bls12_pairing`); `execute` leaves declaration names (N1).')
    R.add('Jaune.Precompile.executeBls12PairingInner_ok_output_length',
          'Jaune.Precompile.bls12PairingCheckInner_ok_output_length', 'declaration', F, '5.3 r2', 'W2-1',
          'Named for `bls12PairingCheckInner`.')
    R.add('Jaune.executePairingCheckInner', 'Jaune.altBn128PairingCheckInner', 'declaration', S,
          '5.1 d3; 5.3 r1', 'W2-1', 'The pairing product loop of the alt_bn128 pairing check '
          '(EIP-197; EELS `alt_bn128_pairing_check`); `execute` leaves declaration names (N1).')
    R.add('Jaune.Precompile.executePairingCheckInner_ok_output_length',
          'Jaune.Precompile.altBn128PairingCheckInner_ok_output_length', 'declaration', F, '5.3 r2',
          'W2-1', 'Named for `altBn128PairingCheckInner`.')

    # ---- W2-1a / W2-1b: the tracer's frame functions mirror the untraced ones (vacate `runFrame` first)
    R.add('Jaune.Trace.runFrame', 'Jaune.Trace.runTop', 'declaration', S, '5.3 r1, r5', 'W2-1a',
          'The traced top-level frame boundary, whose erasure is `Frame.runTop`; named as its mirror.')
    R.add('Jaune.Trace.runFrame_erasure', 'Jaune.Trace.runTop_erasure', 'declaration', S, '5.3 r2',
          'W2-1a', 'Named for `Trace.runTop`.')
    R.add('Jaune.Trace.exec', 'Jaune.Trace.runFrame', 'declaration', S, '5.1 d3; 5.3 r1', 'W2-1b',
          'The traced total frame interpreter, whose erasure is `Frame.run` (N1).')
    R.add('Jaune.Trace.exec_erasure', 'Jaune.Trace.runFrame_erasure', 'declaration', S, '5.3 r2', 'W2-1b',
          'Named for `Trace.runFrame`.')
    R.add('Jaune.Trace.execFueled', 'Jaune.Trace.runFrameFueled', 'declaration', S, '5.1 d3; 5.3 r3',
          'W2-1b', 'The traced fuel-bounded driver, whose erasure is `Frame.runFueled`.')
    R.family(r'Jaune\.Trace\.execFueled_(.+)', r'Jaune.Trace.runFrameFueled_\1', S, '5.3 r2', 'W2-1b',
             'Named for `Trace.runFrameFueled`.')

    # ---------------- W2-2: the result records (decision 4, 6; 5.2 "follows") ----------------
    res_why = ("What the level's `run` returns is its `Result`, under the thing run (5.1 decisions 4, 6); "
               "uppercase `Run` is kept for relations.")
    R.add('Jaune.TopLevel.Run', 'Jaune.TopLevel.Result', 'namespace', F, '5.2; 5.3 r2', 'W2-2',
          'What `TopLevel.run` returns. ' + res_why)
    R.add('Jaune.Frame.TopRun', 'Jaune.Frame.TopResult', 'namespace', F, '5.2; 5.3 r2', 'W2-2',
          'What `Frame.runTopWithRoot` returns (one `Frame.runTop` after W3). ' + res_why)
    R.add('Jaune.TransactionRun', 'Jaune.Transaction.Result', 'namespace', F, '5.2; 5.3 r2, r5', 'W2-2',
          'What `Transaction.run` returns. ' + res_why)
    R.add('Jaune.SystemRun', 'Jaune.SystemCall.Result', 'namespace', F, '5.2; 5.3 r2, r5', 'W2-2',
          'What `SystemCall.run` returns. ' + res_why)
    R.add('Jaune.BodyOperationRun', 'Jaune.Body.OperationResult', 'namespace', F, '5.2; 5.3 r2, r5', 'W2-2',
          'What one recorded step of a block body keeps (`Body.stepRecorded`). ' + res_why)
    rec = USER + ' Bare `run`/`step` is what the fixtures execute; the variant that keeps every ' \
          'operation\'s result, for proofs only, takes the suffix `Recorded` (amended 5.3 rule 3).'
    R.add('Jaune.BlockRun', 'Jaune.Block.BodyRecord', 'namespace', D, '5.2; 5.3 r3 (amended)', 'W2-2',
          'What `Block.runBodyRecorded` returns: the body\'s decoded transactions, every operation\'s '
          'result and the final prefix. ' + rec)
    R.add('Jaune.BlockRun.run', 'Jaune.Block.runBodyRecorded', 'declaration', D, '5.2; 5.3 r3 (amended)',
          'W2-2', 'Proof device: not run by the fixture runner; runs a block body keeping every '
          'operation\'s result. ' + rec)
    R.add('Jaune.BlockRun.run_prefix', 'Jaune.Block.runBodyRecorded_final', 'declaration', D,
          '5.2; Appendix A; 5.3 r2', 'W2-2',
          'The recorded body run\'s final prefix is `Block.runBody`\'s result. ' + USER)
    R.add('Jaune.BlockRun.run_eq', 'Jaune.Block.runBodyRecorded_eq', 'declaration', F, '5.3 r2', 'W2-2',
          'The unfolding equation of `Block.runBodyRecorded`.')
    R.add('Jaune.BlockRun.operationRuns', 'Jaune.Block.BodyRecord.operationResults', 'field', D,
          '5.2; 5.3 r2', 'W2-2', 'The list of `Body.OperationResult`, named for its element type. ' + USER)
    R.add('Jaune.BlockRun.phases', 'Jaune.Block.BodyRecord.phases', 'declaration', F, '5.2; 5.1 d9 (H3)',
          'W2-2', 'The five phases as a view of `Block.BodyRecord` (H3); added after the inventory, at '
          'Jaune `f944b1687`.', loc='Jaune/Run/BodyPhases.lean:44')
    R.add('Jaune.exists_blockRun', 'Jaune.Block.exists_runBodyRecorded', 'declaration', F, '5.3 r1, r5',
          'W2-2', 'An accepted block core has a `Block.runBodyRecorded` record whose final state is the '
          'post-state.')
    R.add('Jaune.processSystemRun', 'Jaune.SystemCall.run', 'declaration', S, '5.2; 5.3 r2, r5', 'W2-2',
          'Runs a protocol system call (EELS `process_unchecked_system_transaction`) and returns '
          '`SystemCall.Result`.')
    R.add('Jaune.processSystemRun_canonical', 'Jaune.SystemCall.run_canonical', 'declaration', F, '5.3 r2',
          'W2-2', 'Named for `SystemCall.run`.')
    R.add('Jaune.processSystemRun_root_entered', 'Jaune.SystemCall.run_root_entered', 'declaration', F,
          '5.3 r2', 'W2-2', 'Named for `SystemCall.run`.')
    R.add('Jaune.processSystemRun_root_calldata', 'Jaune.SystemCall.run_root_calldata', 'declaration', F,
          '5.3 r2', 'W2-2', 'Named for `SystemCall.run` (private).')
    R.add('Jaune.processCheckedSystemRun', 'Jaune.SystemCall.runChecked', 'declaration', S, '5.3 r3',
          'W2-2', 'A real second function: the call needs code and a successful settlement (EELS '
          '`process_checked_system_transaction`); the suffix says how it differs (5.3 rule 3).')
    R.add('Jaune.processCheckedSystemRun_canonical', 'Jaune.SystemCall.runChecked_canonical',
          'declaration', F, '5.3 r2', 'W2-2', 'Named for `SystemCall.runChecked`.')
    R.add('Jaune.Transaction.settleRun', 'Jaune.Transaction.settle', 'declaration', S, '5.3 r1, r2', 'W2-2',
          'Settles a top-level message\'s result into a `Transaction.Result`; `Run` no longer names a '
          'result.')
    R.family(r'Jaune\.Transaction\.settleRun_(.+)', r'Jaune.Transaction.settle_\1', S, '5.3 r2', 'W2-2',
             'Named for `Transaction.settle`.')

    # ---- W2-3: the block body function and the recorded body step (5.2 decided rows; amended 5.3 rule 3)
    R.add('Jaune.Body.importer', 'Jaune.Block.runBody', 'declaration', D, '5.2; 5.1 d12', 'W2-3',
          'It imports nothing; it decodes and runs a block body, keeping only the final prefix, and is '
          'what the fixtures execute. ' + USER + ' W3-runBody gives it the arguments `(fork, parent, '
          'block)`; this row renames only.')
    R.add('Jaune.Body.importer_legacyGasAccounting', 'Jaune.Block.runBody_legacyGasAccounting',
          'declaration', D, '5.2; 5.3 r2', 'W2-3', 'Named for `Block.runBody`. ' + USER)
    R.add('Jaune.Body.importer_canonical', 'Jaune.Block.runBody_canonical', 'declaration', D,
          '5.2; 5.3 r2', 'W2-3', 'Named for `Block.runBody`. ' + USER)
    R.family(r'Jaune\.Body\.importer_(.+)', r'Jaune.Block.runBody_\1', F, '5.3 r2', 'W2-3',
             'Named for `Block.runBody`.')
    R.add('Jaune.Body.stepRun', 'Jaune.Body.stepRecorded', 'declaration', D, '5.2; 5.3 r3 (amended)', 'W2-3',
          'Proof device: not run by the fixture runner; the body step that also returns the operation\'s '
          'result. `Body.step` keeps its name: it is what the fixtures execute. ' + USER)
    R.add('Jaune.Body.stepRun_prefix', 'Jaune.Body.stepRecorded_next', 'declaration', D, '5.2; 5.3 r2',
          'W2-3', 'The recorded step\'s next prefix is `Body.step`\'s. ' + USER)
    R.family(r'Jaune\.Body\.stepRun_(.+)', r'Jaune.Body.stepRecorded_\1', F, '5.3 r2', 'W2-3',
             'Named for `Body.stepRecorded`.')
    R.family(r'Jaune\.stepRun_(.+)', r'Jaune.Body.stepRecorded_\1', F, '5.3 r2, r5', 'W2-3',
             'Named for `Body.stepRecorded` (private).')
    R.add('Jaune.Body.run', 'Jaune.Body.runRecorded', 'declaration', D, '5.2; 5.3 r3 (amended)', 'W2-3',
          'Proof device: not run by the fixture runner; folds `Body.stepRecorded`, returning every '
          'operation\'s result and the final prefix. ' + USER)
    R.add('Jaune.Body.run_prefix', 'Jaune.Body.runRecorded_final', 'declaration', F, '5.3 r2', 'W2-3',
          'The recorded fold\'s final prefix is the fold of `Body.step` (as `Block.runBodyRecorded_final`).')
    R.family(r'Jaune\.Body\.run_(.+)', r'Jaune.Body.runRecorded_\1', F, '5.3 r2', 'W2-3',
             'Named for `Body.runRecorded`.')

    # ---- W2-4: one word for single-operation semantics (5.2 suggested row)
    step_why = ('The semantics of one instruction is a step, as `NextOp.step` and `MessageOp.step` '
                'already say; `run` is kept for whole runs (5.2 row HaltOp/JumpOp/NextOp).')
    for fam in ('HaltOp', 'JumpOp', 'PlainOp', 'Family', 'Shuffle'):
        R.family(rf'Jaune\.{fam}\.run', rf'Jaune.{fam}.step', S, '5.2; 5.3 r1', 'W2-4', step_why)
        R.family(rf'Jaune\.{fam}\.runCore', rf'Jaune.{fam}.stepCore', S, '5.2; 5.3 r1', 'W2-4', step_why)
        R.family(rf'Jaune\.{fam}\.runCore_(.+)', rf'Jaune.{fam}.stepCore_\1', S, '5.3 r2', 'W2-4',
                 'Named for the renamed step.')
        R.family(rf'Jaune\.{fam}\.run_(.+)', rf'Jaune.{fam}.step_\1', S, '5.3 r2', 'W2-4',
                 'Named for the renamed step.')
        R.family(rf'Jaune\.RunInvariants\.{fam}\.runCore_(.+)', rf'Jaune.RunInvariants.{fam}.stepCore_\1',
                 S, '5.3 r2', 'W2-4', 'Named for the renamed step.')
        R.family(rf'Jaune\.RunInvariants\.{fam}\.run_(.+)', rf'Jaune.RunInvariants.{fam}.step_\1', S,
                 '5.3 r2', 'W2-4', 'Named for the renamed step.')

    # ---- W2-5: the tracer's certified outputs (5.2 suggested row)
    cert = 'A traced output with the proof that it erases to the untraced function\'s; not a level\'s ' \
           '`Result` (5.2 row "the tracer\'s `Jaune.Trace.…Result` structures").'
    for old, new in [('CertifiedResult', 'Certified'), ('Result', 'CertifiedFueled'),
                     ('ExecutionResult', 'CertifiedFrame'), ('FrameResult', 'CertifiedTop'),
                     ('PreparedResult', 'CertifiedPrepared'), ('InputResult', 'CertifiedInput'),
                     ('TransactionResult', 'CertifiedTransaction')]:
        R.add(f'Jaune.Trace.{old}', f'Jaune.Trace.{new}', 'namespace', S, '5.2; 5.3 r1', 'W2-5', cert)

    # ---------------- W2-6: the window (decision 11) ----------------
    win = ('EIP-2935/EIP-7709 `BLOCKHASH_SERVE_WINDOW = 256`; EELS `recent_blocks = chain.blocks[-255:]` '
           '(5.3 rule 6, checked 2026-11-29).')
    R.add('Jaune.BlockChain.blocks', 'Jaune.BlockChain.window', 'field', D, '5.2; 5.1 d11', 'W2-6',
          'The chain keeps the 255 newest blocks, not its blocks. ' + win)
    R.add('Jaune.appendBlock', 'Jaune.advanceWindow', 'declaration', D, '5.2; 5.1 d11', 'W2-6',
          'Pushes a block onto a FIFO window of 255, dropping the oldest ("as much a deletion as it is '
          'an addition", user).')
    R.family(r'Jaune\.appendBlock_(.+)', r'Jaune.advanceWindow_\1', F, '5.3 r2', 'W2-6',
             'Named for `advanceWindow`.')
    R.add('Jaune.BlockChain.retained', 'Jaune.BlockChain.servedWindow', 'declaration', D, '5.2; 5.1 d11',
          'W2-6', 'The blocks whose hashes `BLOCKHASH` serves. ' + win)
    R.add('Jaune.BlockChain.retained_eq_blocks', 'Jaune.BlockChain.servedWindow_eq_window', 'declaration',
          F, '5.3 r2', 'W2-6', 'Named for `servedWindow` and the field `window`.')
    R.family(r'Jaune\.BlockChain\.retained_(.+)', r'Jaune.BlockChain.servedWindow_\1', F, '5.3 r2', 'W2-6',
             'Named for `servedWindow`.')
    R.add('Jaune.getLast256BlockHashes_of_mem_retained',
          'Jaune.getLast256BlockHashes_of_mem_servedWindow', 'declaration', F, '5.3 r2', 'W2-6',
          'Named for `servedWindow`.')
    R.add('Jaune.BlockChain.RetainedHistoryValid', 'Jaune.BlockChain.WindowValid', 'declaration', D,
          '5.2; 5.1 d11', 'W2-6', 'The window is hash-linked, wire-representable and long enough for '
          '`BLOCKHASH`. ' + win)
    R.add('Jaune.BlockChain.retainedHistoryValid_appendBlock', 'Jaune.BlockChain.windowValid_advanceWindow',
          'declaration', F, '5.3 r2', 'W2-6', 'Named for `WindowValid` and `advanceWindow`.')
    R.add('Jaune.CheckedBlockChain.retainedHistory', 'Jaune.CheckedBlockChain.windowValid', 'field', F,
          '5.3 r2', 'W2-6', 'The field holds a proof of `BlockChain.WindowValid`.')

    # ---------------- W2-7: the predicate of a history (decision 7, 8) ----------------
    R.add('Jaune.KeptHistory', 'Jaune.IsHistory', 'namespace', D, '5.2; 5.1 d7, d8', 'W2-7',
          'The predicate form of the record `History` is `IsHistory` (5.1 decision 7); "kept" means only a '
          'committed frame after this goal (5.2 note).')

    # ---------------- N5: names with `import` that import nothing ----------------
    R.add('fixtureImportFork', 'fixtureBlockFork', 'declaration', S, '5.1 d2; N5', 'W2-8',
          'Main.lean: selects the fork that runs a fixture block; it imports nothing.', layer='adapter')
    R.add('Jaune.CheckedBlockChain.ofImport', 'Jaune.CheckedBlockChain.ofRunCanonical', 'declaration', S,
          '5.1 d2; N5', 'W3-entry', 'Witness of a successful checked add; replaced by one witness of '
          '`BlockChain.runCanonical` in W3 (A1).', require=True)

    # ---------------- W3 rows: names that arrive with a structural change and its bridge ----------------
    R.add('Jaune.stateTransitionUsing', 'Jaune.BlockChain.runBlock', 'declaration', D, '5.2; 5.1 d5, d13',
          'W3-runBlock', 'The block function, with the typed `BlockChain.RunError` (decision 13); added '
          'beside the old definition, which is deleted after the bridge `stateTransitionUsing = '
          '(runBlock ..).mapError RunError.render`.')
    R.add('Jaune.KeptBlock', 'Jaune.Block.Run', 'namespace', D, '5.2; 5.1 d9, d10', 'W3-block-run',
          'One record of a block the chain ran, carrying `runBlock cfg parent block = .ok post` (H2); takes '
          'the parameter `cfg` and absorbs `KeptStep`.')
    R.add('Jaune.KeptStep.of_transition', 'Jaune.Block.Run.of_runBlock', 'declaration', S, '5.3 r1, r5',
          'W3-block-run', 'A successful `runBlock` gives a `Block.Run cfg` (one direction of A3).')
    R.add('Jaune.KeptStep.gasLimit_lt', 'Jaune.Block.Run.gasLimit_lt', 'declaration', S, '5.3 r5',
          'W3-block-run', 'Moves with the record `KeptStep` is folded into.')
    R.add('Jaune.BodyRun', 'Jaune.Block.BodyRecord.Phases', 'namespace', D, '5.2; 5.1 d9 (H3)',
          'W3-phases', 'The five phases become a view of `Block.BodyRecord` (H3). ' + USER)
    R.add('Jaune.BodyPhase', 'Jaune.Body.Phase', 'namespace', S, '5.3 r5', 'W3-phases',
          'One phase of a body run, under `Body` (5.3 rule 5).')
    R.add('Jaune.Frame.runTopWithRoot', 'Jaune.Frame.runTop', 'declaration', F, '5.2; 5.3 r3', 'W3-top',
          'One `Frame.runTop` returning `Frame.TopResult`; the projection `Frame.runTop` is deleted first '
          '(bridge: old `runTop f = (runTopWithRoot f).map TopResult.result`).')
    R.family(r'Jaune\.Frame\.runTopWithRoot_(.+)', r'Jaune.Frame.runTop_\1', F, '5.3 r2', 'W3-top',
             'Named for the one `Frame.runTop`.')
    R.add('Jaune.stateTransitionScheduledTyped', 'Jaune.BlockChain.runBlockAt', 'declaration', S,
          'A1; 5.3 r3', 'W3-entry', 'The named adapter after fork selection (the runner and the consensus '
          'engine call it); stated equation: `runBlock cfg ch b` is the chain-id check, `cfg.forkAt`, then '
          '`runBlockAt cfg f ch b`.')
    R.family(r'Jaune\.stateTransitionScheduledTyped_(.+)', r'Jaune.BlockChain.runBlockAt_\1', S, '5.3 r2',
             'W3-entry', 'Named for `BlockChain.runBlockAt`.')
    R.add('Jaune.stateTransitionCoreTyped', 'Jaune.BlockChain.runBlockWith', 'declaration', S,
          'A1; 5.3 r3', 'W3-entry', 'The shared core, parameterised by the error embedding and the ommer '
          'check; the suffix says how it differs.')
    R.family(r'Jaune\.stateTransitionCoreTyped_(.+)', r'Jaune.BlockChain.runBlockWith_\1', S, '5.3 r2',
             'W3-entry', 'Named for `BlockChain.runBlockWith`.')
    R.add('Jaune.importCore', 'Jaune.BlockChain.runCanonical', 'declaration', S, 'A1; N5', 'W3-entry',
          'Checks the envelope\'s EIP-7934 size, runs the block and splits operational failures from '
          'rejections; the one adapter the fixture lanes call.')
    R.add('Jaune.stateTransitionOmmersCheck', 'Jaune.checkNoOmmers', 'declaration', S, '5.3 r1', 'W2-8',
          'Rejects a post-Paris body that carries ommers; not an entry point.')
    return R.rows


def merge(map_path, rows):
    data = json.loads(Path(map_path).read_text())
    keep = [e for e in data['entries'] if f'goal: {GOAL}' not in e.get('notes', '')]
    data['entries'] = keep + rows
    Path(map_path).write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('decls')
    ap.add_argument('--write-map')
    ap.add_argument('--batch')
    ap.add_argument('--out')
    ap.add_argument('--tsv')
    a = ap.parse_args()
    rows = build(load(a.decls))
    if a.write_map:
        merge(a.write_map, rows)
    if a.batch and a.out:
        base = json.loads(Path(a.write_map or 'scripts/naming-map.json').read_text())
        sel = [r for r in rows if r['notes'].split('; ')[-1] == f'batch: {a.batch}']
        out = {k: base[k] for k in ('schema_version', 'retired_tokens', 'allowed_abbreviations')}
        out['entries'] = sel
        Path(a.out).write_text(json.dumps(out, indent=2, ensure_ascii=False) + '\n')
    if a.tsv:
        with open(a.tsv, 'w') as f:
            for r in rows:
                kv = dict(x.split(': ', 1) for x in r['notes'].split('; '))
                f.write('\t'.join([r['old'], r['new'], r['kind'], kv['status'], kv['goal-rule'], kv['batch'],
                                   r['source']]) + '\n')
    print(len(rows), 'rows', file=sys.stderr)


if __name__ == '__main__':
    main()
