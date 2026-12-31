#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
out="$root/verification/rerun"
mkdir -p "$out"
cd "$root/lean"
lake env lean --version
lake build SparseBoundary
lake env lean ../verification/Audit.lean
cd "$root/lean-eg"
python3 ../verification/verify_sparse.py --out "$out"
lake env lean ../verification/AuditEG.lean
lake env lean ../verification/AuditExact.lean
lake env lean ../verification/AuditExample.lean
cd "$root"
python3 verification/replay.py --log "$out/kernel-primary.log"
python3 lean-eg/FiniteChecks/run.py --out "$out/finite-exact.log"
cd "$root/lean-eg"
lake env lean ../verification/NineTie.lean > "$out/nine-tie.log"
cat "$out/nine-tie.log"
