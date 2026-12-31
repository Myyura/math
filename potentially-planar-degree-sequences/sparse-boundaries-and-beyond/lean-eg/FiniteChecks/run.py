#!/usr/bin/env python3
"""Regenerate all finite records and run the Lean proofs in a bounded order."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import time
import sys


here = Path(__file__).resolve().parent
root = here.parent
data = root / '.lake' / 'finite-data'
objs = root / '.lake' / 'build' / 'lib' / 'lean'
env = dict(os.environ)
env.setdefault("LEAN_NUM_THREADS", "2")


def run(*args, cwd=root):
    task = subprocess.run([str(x) for x in args], cwd=cwd, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if task.returncode:
        print(task.stdout, flush=True)
        task.check_returncode()
    return task.stdout


def digest(path):
    sha = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1024*1024), b''):
            sha.update(chunk)
    return sha.hexdigest()


def plugin(name):
    matches = [p for p in objs.glob('*HalfBound_' + name + '.*')
               if p.suffix in ('.dylib', '.so', '.dll')]
    if len(matches) != 1:
        raise RuntimeError(f'Expected one Lake-built library for {name}: {matches}')
    return '--plugin=' + str(matches[0])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--reuse-data', action='store_true',
                    help='keep generated compact records if already present')
    ap.add_argument('--no-plugin', action='store_true',
                    help='run the same Lean proof without precompiling runtime modules')
    ap.add_argument('--out', type=Path, default=data / 'verification.log')
    opt = ap.parse_args()
    data.mkdir(parents=True, exist_ok=True)
    (objs / 'FiniteChecks').mkdir(parents=True, exist_ok=True)
    opt.out.parent.mkdir(parents=True, exist_ok=True)
    with opt.out.open('w') as log:
        def report(msg):
            print(msg.rstrip(), flush=True)
            print(msg.rstrip(), file=log, flush=True)

        report(run('lake', 'env', 'lean', '--version'))
        libraries = ['ExactStackRuntime', 'ExactGroupsRuntime',
                     'ExactPacking', 'ExactPay', 'ExactScreenRuntime']
        targets = ['HalfBound.ExactStream', 'HalfBound.ExactFamilyKeys', 'HalfBound.ExactGroups',
                   'HalfBound.ExactFamilyKeysExtra', 'HalfBound.ExactScreen',
                   'HalfBound.ExactFinalMiddle']
        if not opt.no_plugin:
            targets.extend('+HalfBound.' + m + ':dynlib' for m in libraries)
        report(run('lake', 'build', *targets).splitlines()[-1])
        env['LEAN_PATH'] = run('lake', 'env', 'printenv', 'LEAN_PATH').strip().splitlines()[-1]
        plugins = [] if opt.no_plugin else [plugin(m) for m in libraries]
        if not opt.reuse_data:
            run('c++', '-O3', '-std=c++17', here / 'generate.cpp', '-o', data / 'gen')
            report(run(data / 'gen', '8', '31', cwd=data))
            report(run(data / 'gen', '--groups', here / 'families.txt', cwd=data))
            report(run(data / 'gen', '--extra', here / 'extra.txt', cwd=data))
        for i in [*range(8,32), 'Groups', 'Extra', 'Screen', 'Orders']:
            name = 'Order' + str(i) if isinstance(i, int) else i
            src = here / (name + '.lean')
            obj = objs / 'FiniteChecks' / (name + '.olean')
            if name not in ('Orders', 'Screen'):
                buf = data / (name + '.txt')
                report(f'{name}.txt bytes {buf.stat().st_size} sha256 {digest(buf)}')
            # Load native prerequisites before the module that uses them.
            if i == 'Screen':
                flags = plugins[2:]
            elif i in ('Groups', 'Extra'):
                flags = plugins[:2]
            else:
                flags = [] if i == 'Orders' else plugins[:1]
            start = time.monotonic()
            text = run('lean', *flags, '-o', obj.relative_to(root), src.relative_to(root))
            report(text)
            match = re.search(r'depends on axioms:\s*\[([^\]]*)\]', text)
            if not match:
                raise RuntimeError('No axiom report for ' + name)
            axioms = {x.strip() for x in match.group(1).split(',')}
            logic = {'propext', 'Classical.choice', 'Quot.sound'}
            extra = axioms - logic
            expected = 22 if i == 'Orders' else 0 if i in (8,9) else 1
            if len(extra) != expected or any('._native.native_decide.ax_' not in x for x in extra):
                raise RuntimeError(f'Unexpected axioms for {name}: {extra}')
            report(f'PASS {name} {time.monotonic()-start:.1f}s')
        report(run(sys.executable, here / 'check_final.py'))
    print('All Lean checks passed, including the unrestricted theorems.')


if __name__ == '__main__':
    main()

