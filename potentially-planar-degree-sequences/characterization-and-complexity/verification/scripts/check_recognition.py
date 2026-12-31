#!/usr/bin/env python3
"""Build, audit and replay the additions to the recognition manuscript.

The full option also runs the two established audits in the standalone
supplement. No command fetches any sources beyond the Lake dependencies.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

support = Path(__file__).resolve().parents[2]
wagner = support / 'lean' / 'packages' / 'planarity'
revision = support / 'lean'
env = dict(os.environ)
env.setdefault('LEAN_NUM_THREADS', '3')
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--full', action='store_true',
                    help='also run both previous audits in the standalone supplement')
args = parser.parse_args()


def run(root, *cmd, local=None):
    res = subprocess.run(cmd, cwd=root, env=local or env, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    if res.returncode:
        print(res.stdout, flush=True)
        res.check_returncode()
    return res.stdout


def build(root, *mods):
    output = run(root, 'lake', 'build', *mods)
    print(output.rstrip().splitlines()[-1], flush=True)


def audit(root, file, replay, local=None):
    launch = [] if local else ['lake', 'env']
    source = (root / file).read_text(encoding='utf-8')
    queries = re.findall(r'^#print axioms (\S+)$', source, re.M)
    output = run(root, *launch, 'lean', file, local=local)
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
    if not queries or len(set(queries)) != len(queries) or len(rows) != len(queries):
        raise SystemExit(f'Unexpected declarations in {file}')
    for query, (name, values) in zip(queries, rows):
        if name not in {query, 'Recognition.' + query}:
            raise SystemExit(f'Expected {query}, got {name}')
        extra = {x.strip() for x in values.split(',') if x.strip()} - allowed
        if extra:
            raise SystemExit(f'{name} needs {extra}')
    print(output, end='', flush=True)
    log = run(root, *launch, 'leanchecker', '-v', *replay, local=local)
    checked = set(re.findall(r'^replaying (\S+)$', log, re.M))
    if set(replay) - checked:
        raise SystemExit(f'Missing modules: {sorted(set(replay) - checked)}')
    print(log, end='', flush=True)
    return len(rows), checked


print(run(wagner, 'lean', '--version').strip(), flush=True)
mods = re.findall(r'^import (\S+)$', (wagner / 'AuditRecognition.lean').read_text(), re.M)
build(wagner, *mods, 'WireSearch', 'StellationResult')
example = Path('../../../verification/scripts/BoundaryExample.lean')
guards = re.findall(r'^#guard\s', (wagner / example).read_text(), re.M)
if len(guards) != 14:
    raise SystemExit(f'Expected 14 checks in {example}, found {len(guards)}')
print(run(wagner, 'lake', 'env', 'lean', str(example)), end='')
print(f'Section 4.1 five-vertex example passed all {len(guards)} checks.', flush=True)
count, checked = audit(wagner, 'AuditRecognition.lean',
                       mods + ['RingOrder', 'TriangleOrder', 'SeamOrder'])
# FixedBudget imports only StellationResult. Use its dependency tree here
# so the two papers' copies of LeanPool cannot shadow one another.
path = run(wagner, 'lake', 'env', 'printenv', 'LEAN_PATH').strip()
module = 'PlanarDegreeSequences.BudgetFlow'
with TemporaryDirectory() as tmp:
    local = dict(env, LEAN_PATH=tmp + os.pathsep + path)
    (Path(tmp) / 'PlanarDegreeSequences').mkdir()
    for name in ['PlanarDegreeSequences.FixedBudget', module]:
        file = Path(*name.split('.'))
        run(revision, 'lean', str(file.with_suffix('.lean')), '-o',
            str(Path(tmp) / file.with_suffix('.olean')), local=local)
    more, extra = audit(revision, 'AuditBudgetFlow.lean', [module], local=local)
print(f'Checked {count + more} declarations. Kernel replay succeeded for '
      f'{len(checked | extra)} distinct modules.', flush=True)
if args.full:
    print('Checking the revised reduction, arithmetic, disk and budget statements.', flush=True)
    build(revision, 'PlanarDegreeSequences', module)
    subprocess.run([sys.executable, '-E', '-B', 'check.py', '--skip-build'],
                   cwd=revision, env=env, check=True)
    print('Checking the direct separator algorithm and Figure 8.', flush=True)
    subprocess.run([sys.executable, '-E', '-B', str(Path(__file__).with_name('check_direct.py'))],
                   cwd=support / 'verification', env=env, check=True)
    print(run(wagner, 'lake', 'env', 'lean', '../../../verification/scripts/Figure8.lean'), end='')
