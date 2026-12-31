#!/usr/bin/env python3
"""Rebuild the manuscript entry point, check declarations and replay local modules."""
from pathlib import Path
import argparse
import os
import re
import subprocess

here = Path(__file__).resolve().parent
os.chdir(here)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--skip-build", action="store_true", help="use a completed build")
parser.add_argument("--no-replay", action="store_true", help="only check the named declarations")
args = parser.parse_args()
if not args.skip_build:
    subprocess.run(["lake", "build"], check=True)
result = subprocess.run(["lake", "env", "lean", "Audit.lean"],
                        stdout=subprocess.PIPE, text=True)
print(result.stdout, end="")
result.check_returncode()
rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", result.stdout)
queries = [line.split()[-1] for line in Path("Audit.lean").read_text().splitlines()
           if line.startswith("#print axioms ")]
expected = len(queries)
if not expected or len(rows) != expected or len(set(name for name, _ in rows)) != expected:
    raise SystemExit("Axiom audit count mismatch")
for query, (name, _) in zip(queries, rows):
    if name != query and name != "Recognition." + query:
        raise SystemExit(f"Expected {query}, got {name}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, values in rows:
    extra = {part.strip() for part in values.split(",") if part.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses {extra}")
print(f"Checked {expected} declarations.", flush=True)
if not args.no_replay:
    modules = sorted(f.stem for f in Path("packages/planarity").glob("Revision*.lean"))
    modules += ["Triangulation.Layers", "EliminationResult", "PartitionInput",
                "TraceDeterminant", "PlanarDegreeSequences"]
    # LeanChecker accepts namespace prefixes. The last name includes the fixed-budget library.
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "3")
    targets = set(modules) | {"PlanarDegreeSequences." + f.stem
                              for f in Path("PlanarDegreeSequences").glob("*.lean")}
    replay = subprocess.run(["lake", "env", "leanchecker", "-v", *modules],
                            stdout=subprocess.PIPE, text=True, env=env)
    print(replay.stdout, end="")
    replay.check_returncode()
    checked = set(re.findall(r"^replaying (\S+)$", replay.stdout, re.MULTILINE))
    if targets - checked:
        raise SystemExit(f"Replay missed {sorted(targets - checked)}")
    print(f"Kernel replay succeeded for {len(checked)} modules.")
