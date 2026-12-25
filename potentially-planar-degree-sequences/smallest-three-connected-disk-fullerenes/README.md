# Smallest Three-Connected Disk-Fullerenes of Prescribed Boundary Length

Zhe Zhang and Renwen Tian

A disk-fullerene is a two-connected cubic plane graph whose outer boundary is a cycle and whose inner faces are pentagons or hexagons. For every boundary length $h \ge 12$, Theorem 1 shows that a three-connected disk-fullerene has at least six hexagons. Up to graph isomorphism, the construction of Deza, Dutour Sikirić and Shtogrin is the unique graph attaining this bound. It has $h+6$ pentagons and $2h+22$ vertices. In particular, the smallest three-connected example with boundary length 12 has 46 vertices.

Corollary 7 shows that the six hexagons can be paired along shared edges exactly when $h=12$ or $13$. Deleting the three corresponding edges from the dual gives connected planar graphs of girth three with degree sets $\{5,12\}$ and $\{5,13\}$ on 25 and 26 vertices, respectively. For $m\ge14$, deleting four edges from the dual with $h=m+2$ gives a connected graph of girth three with degree set $\{5,m\}$ on $m+15$ vertices.

## Proofs and data

| Paper | Formal proof | Reproducible data |
| --- | --- | --- |
| Theorem 1, minimum and uniqueness | [Main.lean](lean/DiskFullerene/Main.lean) | [Triangular face lists](verification/extremal-faces.csv) |
| Corollary 7, matching and degree sets | [DegreeSets.lean](lean/DiskFullerene/DegreeSets.lean) | [25 vertices](verification/m12.adj) and [26 vertices](verification/m13.adj) |
| Table 1, small orders | Finite enumeration with plantri 5.8 | [Totals](verification/census-by-order.csv) and [matches](verification/table-1.csv) |

The [Lean guide](lean/README.md) gives the formal statements, their scope, and kernel replay instructions. The [verification guide](verification/README.md) explains how to regenerate and check the data with [replay.py](verification/replay.py).

## The 26-vertex example

![Degree-13 dual disk with three dashed matching edges](verification/m13.svg)

First add a vertex $w$ in the outer face and join it to the thirteen hollow vertices. Then remove the three dashed edges. Each vertex other than $w$ now has degree five. The example supplies an upper bound on the least order for this degree set.
