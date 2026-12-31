#!/usr/bin/env python3
"""Recompute the groups, generate and replay each certificate, then optionally run Lean."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
env = os.environ.copy()
env.setdefault("LEAN_NUM_THREADS", "2")


def run(*args, cwd=None, **kw):
    subprocess.run(list(map(str, args)), cwd=cwd, env=env, check=True, **kw)


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def check(w):
    for name in ("screen", "generate", "check"):
        run(os.environ.get("CXX", "c++"), "-O3", "-std=c++17", here/(name+".cpp"), "-o", w/name)
    keys = w/"keys.txt"
    with keys.open("wb") as out:
        run(w/"screen", stdout=out)
    require(keys.read_bytes() == (here/"groups.txt").read_bytes(), "group list mismatch")
    print("Arithmetic screen matched groups.txt", flush=True)
    records = w/"records"
    with records.open("wb") as out, (w/"finder.log").open("wb") as finder:
        run(w/"generate", keys, stdout=out, stderr=finder)
    with records.open("rb") as data, (w/"markers").open("wb") as out, (w/"counts").open("wb") as summary:
        run(w/"check", keys, stdin=data, stdout=out, stderr=summary)
    counts = (w/"counts").read_text()
    print(counts.strip(), flush=True)
    with (w/"markers").open("rb") as data:
        run(sys.executable, here/"seeds.py", stdin=data)
    start = int(re.search(r"First part \d+ markers \d+ bytes (\d+)", counts).group(1))
    with records.open("rb") as data:
        for name, size in (("low", start), ("high", -1)):
            buf = data.read(size)
            (w/(name+".txt")).write_bytes(buf)
            print(name, len(buf), "bytes", hashlib.sha256(buf).hexdigest(), flush=True)
            del buf


def formal(w, lib, native, direct=False):
    for path in (here/"lean").glob("*.lean"):
        shutil.copyfile(path, w/path.name)
    shutil.copyfile(lib/"lean-toolchain", w/"lean-toolchain")
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                  cwd=lib, text=True).strip().splitlines()[-1]
    env["LEAN_PATH"] = str(w) + os.pathsep + path
    run("lean", "--version", cwd=w)
    flags = []
    def build(name, extra=()):
        print("Checking", name, flush=True)
        output = subprocess.run(["lean", "-s65536", *extra, "-o", name+".olean", "./"+name+".lean"],
                                cwd=w, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(output.stdout.strip(), flush=True)
        output.check_returncode()
        require("sorryAx" not in output.stdout, "unfinished proof")
        audited = {"StreamStats":["streaming_seven"], "DirectRepairs":["bipyramid_spoke","triangle_chain"],
                   "CommonLift":["first","second","third","fourth","fifth"],"GapPairs":["strict_layout_pairs"],
                   "Four":["four_twos_iff"],"Direct":["long_tail","direct","stability_gap","direct_maximum","direct_classification"],"Tie":["nine_tie","nine_graphic"],
                   "Stability":["bounds","bounds_slack","stability"], "SevenCut":["seven_cut","seven_cut_obstructions"],
                   "SpliceStability":["full_cost","partial_cost"],"Apex":["mixed_apex","ext_payment"],
                   "Mixed":["mixed"],"Proof":["sound"],"Finish":["finish_strict"],
                   "AllOrders":[], "LowOrders":["small_orders","small_maximum","symmetric_minimum_all","six_tie"]}
        if name in audited or name in ("Finite","Final"):
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            expected = {"seeds_ok":set(), "small_candidates":{"low_checked"},
                        "all_residual":{"high_checked"}, "must_pass":{"high_checked","scan_checked"},
                        "narrow_singles":set()}
            if name in audited: expected={k:set() for k in audited[name]}
            if name=="AllOrders":
                expected.update({k:{"low_checked","high_checked","scan_checked"}
                                 for k in ("maximum_all","classification_all","spectrum_all","realization_all")})
            if name=="Final":
                expected={k:{"low_checked","high_checked","scan_checked"} for k in ("maximum","classification")}
            for thm, wanted in expected.items():
                found = re.search(r"'\S+\."+thm+r"' depends on axioms:\s*\[([^\]]+)\]", output.stdout)
                require(found, "missing axiom report: "+thm)
                deps = {x.strip() for x in found.group(1).split(",")}-allowed
                require(deps == {t+"._native.native_decide.ax_1_1" for t in wanted},
                        "unexpected dependencies: "+repr(deps))
    for name in ("StreamStats","DirectRepairs","CommonLift","GapPairs","Narrow",
                 "NarrowGraphSplit","NarrowGraphPack","NarrowGraphOrder","NarrowGraph","Tie",
                 "SevenCut","Apex","Mixed","Filters","PayChain","Proof","Splice","SpliceStability","Restore","Chain",
                 "Four","Finish","One","Medium","Reduction","Stability","Direct","LowOrders"):
        build(name)
    if direct:
        return
    build("StrictRuntime", ["-c", "StrictRuntime.c"])
    if native:
        so = ".dylib" if sys.platform == "darwin" else ".so"
        for m in ("ExactStackRuntime","ExactGroupsRuntime"):
            obj = lib/".lake/build/lib/lean"/("sparseEgBridge_HalfBound_"+m+so)
            require(obj.is_file(), "missing "+str(obj)+" (see README.md)")
            flags.append("--plugin="+str(obj))
        opt = ["-Wl,-undefined,dynamic_lookup"] if sys.platform == "darwin" else []
        local = w/("StrictRuntime"+so)
        run("leanc","-DLEAN_EXPORTING","-O3","-shared","-fPIC",*opt,"StrictRuntime.c","-o",local,cwd=w)
        flags.append("--plugin="+str(local))
    for name in ("Seeds","Small","Screen","Cover","Data","Finite","Wide","Final","AllOrders"):
        build(name, flags if name=="Data" else ())


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", type=Path, help="built supporting/lean-eg directory")
    ap.add_argument("--no-plugin", action="store_true", help="use Lean without precompiled plugins")
    ap.add_argument("--direct",action="store_true",help="run only the proofs independent of enumeration")
    opt=ap.parse_args()
    if opt.direct and not opt.lean:
        ap.error("--direct requires --lean")
    with tempfile.TemporaryDirectory(prefix="sparse-strict-") as tmp:
        work=Path(tmp).resolve()
        if not opt.direct:
            check(work)
        if opt.lean:
            formal(work,opt.lean.resolve(),not opt.no_plugin,opt.direct)
        print("PASS", "direct proofs" if opt.direct else "including the Lean classification and axiom checks" if opt.lean else "C++ and Python checks")
