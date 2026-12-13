import importlib.util
import json
from pathlib import Path
import shutil
import tempfile
import unittest


ROOT = Path(__file__).parents[2]
SCRIPT = ROOT / "scripts" / "check-assurance-manifest.py"
SPEC = importlib.util.spec_from_file_location("check_assurance_manifest", SCRIPT)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)
FILES = ("scripts/assurance-manifest.json", "scripts/ExecutionAxioms.lean",
         MODULE.ADEQUACY_AXIOMS,
         "Jaune/SymbolicPush.lean", "Jaune/SymbolicArithmetic.lean")


class AssuranceManifestTests(unittest.TestCase):
    """Each omission the check exists for fails it; the tracked tree passes."""

    def setUp(self):
        self.root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.root)
        for name in FILES:
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / name, self.root / name)

    def edit(self, name, old, new):
        path = self.root / name
        text = path.read_text(encoding="utf-8")
        self.assertIn(old, text)
        path.write_text(text.replace(old, new, 1), encoding="utf-8")

    def prepare_rename(self):
        # Supply just the import graph for the fixture modules.
        for name, text in {
            "Jaune.lean": "import Jaune.SymbolicPush\nimport Jaune.SymbolicArithmetic\n",
            "Jaune/Run/History.lean": "",
            "Jaune/FrameRun/Adequacy.lean": "",
            "Jaune/FrameRun/Basic.lean": "",
            "Jaune/MessageCall/Measures.lean": "",
            "Jaune/Instructions/WordFacts.lean": "",
            "scripts/JauneUnionAxioms.lean": "import Jaune\nimport Jaune.Check.ExecutionAdequacy\n",
            "JauneConsensus.lean": "import JauneConsensus.Example\n",
            "JauneConsensus/Example.lean": "",
            "scripts/ConsensusUnionAxioms.lean": "import JauneConsensus\n",
        }.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        path = self.root / "scripts/assurance-manifest.json"
        old = path.read_bytes().replace(b".executions_run_entered", b".roots_run_entered")
        path.write_bytes(old)
        return path

    def assert_refused(self, path, reason):
        before = path.read_bytes()
        inode = path.stat().st_ino
        with self.assertRaisesRegex(ValueError, reason):
            MODULE.rename_entered_executions(self.root)
        self.assertEqual(path.read_bytes(), before)
        self.assertEqual(path.stat().st_ino, inode)

    def test_rename_exact_and_idempotent(self):
        path = self.prepare_rename()
        before = path.read_bytes()
        expected = before
        for prefix in (b"Jaune.Block.Run.", b"Jaune.History."):
            expected = expected.replace(prefix + b"roots_run_entered", prefix + b"executions_run_entered")
        self.assertEqual(MODULE.rename_entered_executions(self.root), 2)
        self.assertEqual(path.read_bytes(), expected)
        inode = path.stat().st_ino
        self.assertEqual(MODULE.rename_entered_executions(self.root), 0)
        self.assertEqual(path.stat().st_ino, inode)
        self.assertEqual(path.read_bytes(), expected)

    def test_rename_rejects_mixed_and_unrelated_changes(self):
        path = self.prepare_rename()
        before = path.read_bytes()
        for old, new in ((b".roots_run_entered", b".executions_run_entered"),
                         (b"jaune-adequacy-and-names-v1 A6", b"changed decision"),
                         (b"Classical.choice", b"propext"),
                         (b"\n", b"\r\n")):
            with self.subTest(old=old):
                changed = before.replace(old, new, 1)
                self.assertNotEqual(changed, before)
                path.write_bytes(changed)
                self.assert_refused(path, "original or fully renamed")

    def test_rename_rejects_audit_drift(self):
        path = self.prepare_rename()
        self.edit(MODULE.ADEQUACY_AXIOMS, "Jaune.History.executions_run_entered [Classical.choice, ",
                  "Jaune.History.executions_run_entered [")
        self.assert_refused(path, "nonstandard execution adequacy row: Jaune.History")
        self.edit(MODULE.ADEQUACY_AXIOMS, "Jaune.History.executions_run_entered [",
                  "Jaune.History.executions_run_entered [Classical.choice, ")
        self.edit("scripts/ExecutionAxioms.lean", "#expect_axioms Jaune.SymbolicArithmetic.prepend ", "-- ")
        self.assert_refused(path, "without row")

    def test_rename_checks_both_unions_before_writing(self):
        path = self.prepare_rename()
        for prefix in ("Jaune", "JauneConsensus"):
            with self.subTest(prefix=prefix):
                orphan = self.root / prefix / "Orphan.lean"
                orphan.touch()
                self.assert_refused(path, "outside whole-library axiom audit: " + prefix + r"\.Orphan")
                orphan.unlink()

    def test_tracked_tree_passes(self):
        rows, rules, modules = MODULE.check(self.root)
        self.assertGreater(rows, 0)
        self.assertEqual(modules, 2)

    def test_deleted_row_fails(self):
        self.edit("scripts/ExecutionAxioms.lean",
                  "#expect_axioms Jaune.SymbolicArithmetic.prepend ", "-- ")
        with self.assertRaisesRegex(ValueError, "without row"):
            MODULE.check(self.root)

    def test_deleted_entry_fails(self):
        path = self.root / "scripts/assurance-manifest.json"
        manifest = json.loads(path.read_text(encoding="utf-8"))
        manifest["entries"] = [e for e in manifest["entries"]
                               if e["declaration"] != "Jaune.Frame.Run.strongRec"]
        path.write_text(json.dumps(manifest), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "without manifest entry"):
            MODULE.check(self.root)

    def test_deleted_adequacy_row_fails(self):
        self.edit(MODULE.ADEQUACY_AXIOMS, "#expect_axioms Jaune.History.iff ", "-- ")
        with self.assertRaisesRegex(ValueError, "Jaune.History.iff"):
            MODULE.check(self.root)

    def test_execution_adequacy_file_is_required(self):
        path = self.root / "scripts/assurance-manifest.json"
        manifest = json.loads(path.read_text(encoding="utf-8"))
        manifest["additional_axiom_files"].remove(MODULE.ADEQUACY_AXIOMS)
        removed = MODULE.rows(self.root / MODULE.ADEQUACY_AXIOMS)
        manifest["entries"] = [entry for entry in manifest["entries"] if entry["declaration"] not in removed]
        path.write_text(json.dumps(manifest), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "execution adequacy axiom file is missing"):
            MODULE.check(self.root)

    def test_duplicate_across_audit_files_fails(self):
        with (self.root / MODULE.ADEQUACY_AXIOMS).open("a", encoding="utf-8") as output:
            output.write("#expect_axioms Jaune.Frame.run_iff [Classical.choice, Quot.sound, propext]\n")
        with self.assertRaisesRegex(ValueError, "duplicate #expect_axioms row across files"):
            MODULE.check(self.root)

    def test_unaudited_rule_fails(self):
        self.edit("Jaune/SymbolicArithmetic.lean", "end Jaune.SymbolicArithmetic",
                  "@[simp] theorem extra : True := trivial\n\nend Jaune.SymbolicArithmetic")
        with self.assertRaisesRegex(ValueError, "Jaune.SymbolicArithmetic.extra"):
            MODULE.check(self.root)


if __name__ == "__main__":
    unittest.main()
