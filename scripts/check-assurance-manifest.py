#!/usr/bin/env python3
"""Check that the destination axiom rows and the assurance manifest agree.

Fails when a `#expect_axioms` row in the manifest's axiom files has no manifest
entry, when a manifest entry has no row, when a row's expected set differs from
its entry's, when either side repeats a declaration, or when a public rule of a
coverage module has no row. It reads source only; the Lean build decides whether
each row's set is the declaration's actual axiom closure. Also requires the
whole-library audit to import every Jaune source module transitively.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
import os
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "scripts" / "assurance-manifest.json"
ADEQUACY_AXIOMS = "Jaune/Check/ExecutionAdequacy.lean"
STANDARD_AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
FIELDS = ("declaration", "expected_axioms", "origin", "original_check",
          "property", "destination_check", "downstream_check")

_spec = importlib.util.spec_from_file_location(
    "consumer_boundary", ROOT / "scripts" / "check-consumer-boundary.py")
_boundary = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_boundary)
source_text = _boundary.source_text

ROW = re.compile(r"#expect_axioms\s+(\S+)\s*\[([^\]]*)\]")
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?P<mods>(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|instance|inductive|structure|opaque|axiom)\s+"
    r"(?P<name>[^\s:({\[]+)", re.M)
SCOPE = re.compile(r"^(namespace|end|section)\b\s*(\S*)", re.M)


def rows(path):
    """Declaration -> sorted expected set, from comment-stripped source."""
    found = {}
    for match in ROW.finditer(source_text(path)):
        name = match[1]
        if name in found:
            raise ValueError(f"duplicate #expect_axioms row: {name}")
        found[name] = sorted(a.strip() for a in match[2].split(",") if a.strip())
    return found


def public_rules(path):
    """Fully qualified public theorems/lemmas and Frame.Run-valued defs of a module."""
    text = source_text(path)
    events = sorted([(m.start(), "scope", m) for m in SCOPE.finditer(text)] +
                    [(m.start(), "decl", m) for m in DECL.finditer(text)],
                    key=lambda e: e[0])
    stack, result = [], []
    starts = [m.start() for m in DECL.finditer(text)] + [len(text)]
    for pos, kind, match in events:
        if kind == "scope":
            word, arg = match[1], match[2]
            if word == "namespace":
                stack.append(("namespace", arg.split(".")))
            elif word == "section":
                stack.append(("section", []))
            elif stack:
                stack.pop()
            continue
        if "private" in match["mods"].split():
            continue
        if match["kind"] in ("axiom", "opaque"):
            raise ValueError(f"trust-surface declaration in coverage module: {match['name']}")
        end = min(s for s in starts if s > pos)
        header = re.split(r":=|\n\s*\|", text[pos:end], maxsplit=1)[0]
        rule = match["kind"] in ("theorem", "lemma") or (
            match["kind"] == "def" and re.search(r"\bFrame\.Run\b", header))
        if rule:
            prefix = [p for _, parts in stack for p in parts]
            result.append(".".join(prefix + [match["name"]]))
    if stack:
        raise ValueError(f"unclosed namespace/section in {path.relative_to(ROOT)}")
    return result


def check_union_coverage(root=ROOT, prefix="Jaune", union="JauneUnionAxioms.lean"):
    """Every source module of library `prefix` must be imported by its whole-library audit.

    `prefix` names a source tree `<prefix>/` and its umbrella `<prefix>.lean`; `union`
    is the audit module under scripts/. Jaune's execution layer and the consensus layer
    (`JauneConsensus`, audited by `ConsensusUnionAxioms.lean`) are checked separately.
    """
    tree = root / prefix
    if not tree.is_dir() or not (root / f"{prefix}.lean").is_file():
        raise ValueError(f"missing {prefix} source tree or umbrella")
    paths = [root / f"{prefix}.lean", *sorted(tree.rglob("*.lean"))]
    graph = {".".join(p.relative_to(root).with_suffix("").parts):
             _boundary.imports(p) for p in paths}
    pending = _boundary.imports(root / "scripts" / union)
    reached = set()
    while pending:
        module = pending.pop()
        if module != prefix and not module.startswith(prefix + "."):
            continue
        if module in reached:
            continue
        if module not in graph:
            raise ValueError(f"missing local union-audit dependency: {module}")
        reached.add(module)
        pending.extend(graph[module])
    missing = sorted(set(graph) - reached)
    if missing:
        raise ValueError("modules outside whole-library axiom audit: " + ", ".join(missing))
    return len(reached)


def check(root=ROOT, manifest=None, *, require_adequacy=True):
    if manifest is None:
        manifest = json.loads((root / MANIFEST.relative_to(ROOT)).read_text(encoding="utf-8"))
    if manifest.get("schema") != "jaune-assurance-manifest/1":
        raise ValueError("unknown manifest schema")
    files = [manifest["axiom_file"], *manifest.get("additional_axiom_files", [])]
    if require_adequacy and ADEQUACY_AXIOMS not in files:
        raise ValueError("execution adequacy axiom file is missing from the manifest")
    audited = {}
    for name in files:
        for declaration, expected in rows(root / name).items():
            if declaration in audited:
                raise ValueError(f"duplicate #expect_axioms row across files: {declaration}")
            audited[declaration] = expected
    entries = {}
    for entry in manifest["entries"]:
        missing = [f for f in FIELDS if f not in entry]
        if missing:
            raise ValueError(f"manifest entry {entry.get('declaration')} lacks {missing}")
        name = entry["declaration"]
        if name in entries:
            raise ValueError(f"duplicate manifest entry: {name}")
        if entry["origin"] == "carried" and not entry["original_check"]:
            raise ValueError(f"carried entry without original check: {name}")
        entries[name] = sorted(entry["expected_axioms"])
    only_rows = sorted(set(audited) - set(entries))
    only_entries = sorted(set(entries) - set(audited))
    if only_rows:
        raise ValueError("rows without manifest entry: " + ", ".join(only_rows))
    if only_entries:
        raise ValueError("manifest entries without row: " + ", ".join(only_entries))
    differing = sorted(n for n in audited if audited[n] != entries[n])
    if differing:
        raise ValueError("expected sets differ: " + ", ".join(differing))
    covered = 0
    for module in manifest["coverage_modules"]:
        rules = public_rules(root / module)
        if not rules:
            raise ValueError(f"coverage module declares no rule: {module}")
        unaudited = [r for r in rules if r not in audited]
        if unaudited:
            raise ValueError(f"public rules without row in {module}: " + ", ".join(unaudited))
        covered += len(rules)
    return len(audited), covered, len(manifest["coverage_modules"])


def record_execution_adequacy(root=ROOT):
    path = root / MANIFEST.relative_to(ROOT)
    before = path.read_text(encoding="utf-8")
    manifest = json.loads(before)
    check(root, manifest, require_adequacy=False)
    files = manifest.get("additional_axiom_files", [])
    if ADEQUACY_AXIOMS in files:
        return 0
    if json.dumps(manifest, indent=2, ensure_ascii=False) + "\n" != before:
        raise ValueError("manifest is not in its canonical form")
    new_rows = rows(root / ADEQUACY_AXIOMS)
    if not new_rows or any(axioms != STANDARD_AXIOMS for axioms in new_rows.values()):
        raise ValueError("execution adequacy rows must each pin the three standard axioms")
    manifest["additional_axiom_files"] = [*files, ADEQUACY_AXIOMS]
    manifest["entries"].extend({
        "declaration": name,
        "expected_axioms": axioms,
        "origin": "destination",
        "decision": "jaune-adequacy-and-names-v1 A6",
        "original_check": None,
        "property": "axiom closure equals the standard set exactly",
        "downstream_check": None,
        "destination_check": f"{ADEQUACY_AXIOMS} `#expect_axioms`, built by JauneChecks and JauneUnionAxioms",
    } for name, axioms in new_rows.items())
    check(root, manifest)
    data = (json.dumps(manifest, indent=2, ensure_ascii=False) + "\n").encode()
    write_manifest(path, data, before.encode())
    return len(new_rows)


# This migration accepts only the original A6 manifest or its exact two-name image.
A6_BEFORE_SHA256 = "0fb0519d02f6f48cccbc5d1ed51fba4f27ae2ce274922f062b17adeed440d42a"
A6_RENAMES = {
    "Jaune.Block.Run.roots_run_entered": "Jaune.Block.Run.executions_run_entered",
    "Jaune.History.roots_run_entered": "Jaune.History.executions_run_entered",
}


def rename_entered_executions(root=ROOT):
    path = root / MANIFEST.relative_to(ROOT)
    if path.is_symlink():
        raise ValueError("refusing a symlinked assurance manifest")
    before = path.read_bytes()
    # Recover the exact preimage even on a repeat invocation. Reject partial
    # migrations, extra entries, provenance changes and noncanonical bytes.
    original = before
    updated = before
    for old, new in A6_RENAMES.items():
        source = f'"declaration": "{old}"'.encode()
        target = f'"declaration": "{new}"'.encode()
        original = original.replace(target, source)
        updated = updated.replace(source, target)
    if hashlib.sha256(original).hexdigest() != A6_BEFORE_SHA256 or before not in (original, updated):
        raise ValueError("expected the original or fully renamed A6 manifest")

    adequacy = rows(root / ADEQUACY_AXIOMS)
    for new in A6_RENAMES.values():
        if adequacy.get(new) != STANDARD_AXIOMS:
            raise ValueError(f"missing or nonstandard execution adequacy row: {new}")
    manifest = json.loads(updated)
    check(root, manifest)
    check_union_coverage(root)
    check_union_coverage(root, "JauneConsensus", "ConsensusUnionAxioms.lean")
    if before == updated:
        return 0
    write_manifest(path, updated, before)
    return len(A6_RENAMES)


def write_manifest(path, data, before):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as output:
        pending = Path(output.name)
        try:
            output.write(data)
            output.flush()
            os.fchmod(output.fileno(), path.stat().st_mode & 0o777)
            if path.read_bytes() != before:
                raise ValueError("manifest changed during validation")
            pending.replace(path)
        finally:
            pending.unlink(missing_ok=True)


if __name__ == "__main__":
    options = sys.argv[1:]
    if options not in ([], ["--record-execution-adequacy"], ["--rename-entered-executions"]):
        print("usage: scripts/check-assurance-manifest.py "
              "[--record-execution-adequacy | --rename-entered-executions]", file=sys.stderr)
        sys.exit(2)
    try:
        if options == ["--rename-entered-executions"]:
            changed = rename_entered_executions()
            print(f"Renamed {changed} execution adequacy destinations")
        elif options:
            added = record_execution_adequacy()
            print(f"Recorded {added} new execution adequacy axiom rows")
        n, covered, modules = check()
        union_modules = check_union_coverage()
        consensus_modules = check_union_coverage(
            prefix="JauneConsensus", union="ConsensusUnionAxioms.lean")
    except (OSError, ValueError, KeyError, json.JSONDecodeError) as error:
        print(f"REGRESSION — assurance manifest: {error}", file=sys.stderr)
        sys.exit(1)
    print(f"OK — assurance manifest: {n} rows match {n} entries; "
          f"{covered} public rules in {modules} coverage modules all audited; "
          f"whole-library union imports all {union_modules} Jaune modules; "
          f"consensus union imports all {consensus_modules} JauneConsensus modules")
