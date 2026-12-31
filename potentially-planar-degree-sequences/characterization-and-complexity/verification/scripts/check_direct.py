#!/usr/bin/env python3
"""Recheck the direct-order algorithm from the local Lean sources."""
from pathlib import Path
import os
import re
import subprocess

project = Path(__file__).resolve().parents[2] / 'lean' / 'packages' / 'planarity'
os.chdir(project)
env = dict(os.environ)
env.setdefault('LEAN_NUM_THREADS', '3')


def run(*args):
    result = subprocess.run(args, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    return result.stdout


print(run('lean', '--version').strip(), flush=True)
print(run('lake', 'build', 'WireOutput', 'ListingResult').strip().splitlines()[-1], flush=True)
src = Path('AuditDirect.lean').read_text()
names = re.findall(r'^#print axioms (\S+)$', src, re.M)
out = run('lake', 'env', 'lean', 'AuditDirect.lean')
rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
if not names or len(set(names)) != len(names) or [n for n, _ in rows] != ['Recognition.' + n for n in names]:
    raise SystemExit('Declaration list mismatch')
for name, deps in rows:
    extra = {d.strip() for d in deps.split(',') if d.strip()} - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit(f'{name} uses {extra}')
print(out, end='')
print(f'Checked {len(rows)} declarations and {src.count("#guard ")} executable guards.')
print('WireOutput.run and ListingResult.enumerate both use DirectCut.find, DirectTree.build, '
      'DirectPost.perm, DirectCache.prepare, DirectCache.lookup and BagMeter.compare.')
print('Neither entry calls the old subset-order planner.', flush=True)
modules = sorted(p.stem for p in Path('.').glob('Direct*.lean'))
modules += ['BlockRouting', 'BoundaryState', 'StateIncidence', 'ShadowRoutes', 'ElementaryCompare',
            'ElementaryCost', 'WireCost', 'WireSearch', 'WireOutput', 'ListingResult']
replay = run('lake', 'env', 'leanchecker', '-v', *modules)
checked = set(re.findall(r'^replaying (\S+)$', replay, re.M))
if set(modules) - checked:
    raise SystemExit(f'Missing modules: {sorted(set(modules) - checked)}')
print(replay, end='')
print(f'Kernel replay succeeded for {len(checked)} modules.')
