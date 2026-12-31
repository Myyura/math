#!/usr/bin/env python3
"""Build and audit the ordinary Lean modules of the sparse extension.

Run lean-eg/FiniteChecks/run.py separately for the native_decide certificates.
No external Python modules required.
"""
from pathlib import Path
import argparse
import hashlib
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
BRIDGE = HERE.parent / 'lean-eg'
OBJECTS = BRIDGE / '.lake/build/lib/lean'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
env = dict(os.environ)
env.setdefault("LEAN_NUM_THREADS", "3")


def run(*args, show=True):
    r = subprocess.run(args, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, cwd=BRIDGE)
    if r.returncode or show:
        print(r.stdout, end="", flush=True)
    r.check_returncode()
    return r.stdout


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def local_modules():
    # FiniteChecks compiles separately with generated data and native plugins.
    # Keep the general verification algorithms and proofs in HalfBound here.
    paths = list(BRIDGE.glob('*.lean'))
    for root in BRIDGE.iterdir():
        if root.is_dir() and not root.name.startswith('.') and root.name != 'FiniteChecks':
            paths.extend(root.rglob('*.lean'))
    return {'.'.join(p.relative_to(BRIDGE).with_suffix('').parts): p for p in paths}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path,
                        help='write audit logs to this directory')
    parser.add_argument('--skip-replay', action='store_true',
                        help='only compile and check theorem signatures and axioms')
    opt = parser.parse_args()
    if opt.out:
        opt.out.mkdir(parents=True, exist_ok=True)

    def save(name, body):
        if opt.out:
            (opt.out / name).write_text(body, encoding='utf-8')

    modules = local_modules()
    targets = sorted({m.split('.')[0] for m in modules})
    version = run('lake', 'env', 'lean', '--version')
    build = run('lake', 'build', *targets, show=False)
    print(build.splitlines()[-1], flush=True)
    save('build-sparse.log', version + '$ lake build ' + ' '.join(targets) + '\n' + build)
    snapshot = {}
    for name, src in sorted(modules.items()):
        obj = OBJECTS / src.relative_to(BRIDGE).with_suffix('.olean')
        snapshot[name] = (digest(src), digest(obj))
    audit = HERE / 'AuditSparse.lean'
    wanted = re.findall(r"^#print axioms (\S+)", audit.read_text(), re.M)
    output = run('lake', 'env', 'lean', str(audit), show=False)
    results = re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        output)
    if not wanted or [n for n, _ in results] != wanted:
        raise SystemExit('Missing or unexpected theorem in axiom report:\n' + output)
    for name, axioms in results:
        unexpected = {x.strip() for x in axioms.split(',') if x.strip()} - STANDARD
        if unexpected:
            raise SystemExit(f'{name} depends on {unexpected}')
    save('axioms-sparse.log', output)
    print(f'PASS type checks and axiom audit for {len(results)} declarations.', flush=True)
    if opt.skip_replay:
        return
    cmd = ['lake', 'env', 'leanchecker', '-v', *targets]
    print(' '.join(cmd), flush=True)
    replay = run(*cmd, show=False)
    seen = set(re.findall(r'^replaying (\S+)', replay, re.M))
    if not set(modules) <= seen:
        raise SystemExit('Not replayed: ' + str(set(modules)-seen))
    manifest = [version.rstrip(), '$ ' + ' '.join(cmd), replay.rstrip(),
                'SHA-256 of source and compiled object, by module']
    for name, src in sorted(modules.items()):
        obj = OBJECTS / src.relative_to(BRIDGE).with_suffix('.olean')
        if snapshot[name] != (digest(src), digest(obj)):
            raise SystemExit('A file changed during replay: ' + name)
        manifest.append(' '.join((name, *snapshot[name])))
    status = f'PASS kernel replay of {len(modules)} local lean-eg modules (excluding FiniteChecks)'
    manifest.append(status)
    save('kernel-sparse.log', '\n'.join(manifest) + '\n')
    print(status)


if __name__ == '__main__':
    main()
