#!/usr/bin/env python3
"""Check the three unrestricted theorems and the kernel-only large-order results."""
from pathlib import Path
import os
import re
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent.parent
    target = root / '.lake/build/lib/lean/FiniteChecks/Final.olean'
    env = dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS', '2')
    task = subprocess.run(['lake', 'env', 'lean', '-o', str(target),
                           'FiniteChecks/Final.lean'], cwd=root, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(task.stdout, end='')
    task.check_returncode()
    reports = re.findall(r"'HalfBound\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", task.stdout)
    logic = {'propext', 'Classical.choice', 'Quot.sound'}
    names = ['exact_' + str(i) for i in range(10,32)]
    names.extend(['screen_checked', 'groups_checked', 'extra_checked'])
    computed = {n+'._native.native_decide.ax_1_1' for n in names}
    general = {'exact_maximum', 'exact_graph', 'exact_odd_tie'}
    analytic = {'exact_maximum_large', 'exact_equality_large'}
    if {name for name, _ in reports} != general | analytic or len(reports) != 5:
        sys.exit('Incomplete or unexpected axiom reports.')
    for name, entries in reports:
        expected = logic | (computed if name in general else set())
        observed = {s.strip() for s in entries.split(',')}
        if observed != expected:
            sys.exit(f'{name} has a different axiom set: {observed ^ expected}')
    print('PASS 3 all-order results with 25 native decisions each.')
    print('PASS 2 large-order results with only the 3 standard logical axioms.')


if __name__ == '__main__':
    main()
