# Verifying the recognition paper

Use Lean 4.34.1 via elan, Git, Python 3.10 or later and a Unix-like shell. Run these commands from the paper directory, `characterization-and-complexity`. Lake pins mathlib and the other external dependencies. The first run needs network access unless they are cached.

~~~sh
shasum -a 256 -c SHA256SUMS
(cd lean/packages/planarity && lake exe cache get)
(cd lean && lake exe cache get)
python3 -E -B verification/scripts/check_recognition.py --full
~~~

On Linux, `sha256sum -c SHA256SUMS` also works. Omit `--full` to run the smaller set of additional checks. The full command builds the selected modules, checks the declarations and their axiom dependencies and runs Lean's kernel checker. See the [theorem index and hypotheses](../lean/) for the precise scope.

The results directory contains the [additional checks](results/recognition-additions.txt), [revised results](results/recognition-results.txt), [algorithm and Figure 8](results/recognition-algorithm.txt) and [finite disk tests](results/recognition-disks.txt).

## Independent checks

Run these from the same paper directory.

~~~sh
python3 -E -B verification/scripts/interval_degree_balances.py --atlas
python3 -E -B verification/scripts/ppds_matching19_audit.py
python3 -E -B verification/scripts/ppds_disk_audit.py
~~~

The interval test compares degree multisets through seven vertices with the bundled atlas. The matching test checks the histograms and the packing instances behind the rank construction. The disk test checks the finite gluing examples.

To reproduce the census in Section 2.2, supply a [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/) executable. The supplementary proof of the one-two repair in Section 5.2 is [MidpointRepair](../lean/PlanarDegreeSequences/MidpointRepair.lean).

~~~sh
python3 -E -B verification/scripts/midpoint_census.py --plantri /path/to/plantri
(cd lean && lake build PlanarDegreeSequences.MidpointRepair)
~~~

## Matching the arXiv attachment

The attachment's Lean files are preserved byte for byte here. Use this mapping for paths in its comments. Lake manifests and Python launchers use the repository paths.

| Attachment, relative to the two supporting directories | Repository |
| --- | --- |
| recognition, lean-revision | [lean](../lean/) |
| recognition, lean-wagner | [lean/packages/planarity](../lean/packages/planarity/) |
| recognition, lean | [lean/packages/recognition](../lean/packages/recognition/) |
| recognition, verification | [verification](./) |
| sparse, lean and lean-eg | [graphs](../lean/packages/graphs/) and [sparse](../lean/packages/sparse/) |

The sparse dependency here uses only the modules needed by the recognition project. The [extremal paper](../../sparse-boundaries-and-beyond/) has a separate Lake project.

## Earlier checks

The [combined v2 archive](https://github.com/Myyura/math/tree/5c4c065bdb78477948b1d393f894eed2cc6b5653/potentially-planar-degree-sequences/characterization-and-complexity/verification) preserves the previous audits and logs. The earlier standalone Python checks remain in this directory. Use the commands above for this paper. In particular, the nineteen-round construction is checked by [ppds_matching19_audit.py](scripts/ppds_matching19_audit.py).
