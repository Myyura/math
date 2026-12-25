# Three-connected disk-fullerenes

This directory archives the Lean proofs of Theorem 1 and Corollary 7 of *Smallest Three-Connected Disk-Fullerenes of Prescribed Boundary Length*. For every integer $h \ge 12$, a three-connected $h$-disk-fullerene has at least six hexagons. For each $h$, exactly one graph up to isomorphism attains this bound. It has $h+6$ pentagons and $2h+22$ vertices.

## Theorem 1

The formal statement is `DiskFullerene.MainStatement`. The embedding is represented by cyclic neighbor lists and oriented face boundaries. The faces cover each directed edge once and give Euler characteristic two. Three-connectivity is expressed by reachability after deletion of at most two vertices. Uniqueness uses isomorphism of the underlying graphs, allowing relabeling and reflection. The interpretation as a plane embedding uses the standard correspondence between rotation systems and cellular embeddings in orientable surfaces. A separate formalization of that topological correspondence is outside the scope of this archive. [Definitions and statement](DiskFullerene/Map.lean)

| Result | Lean declaration |
| --- | --- |
| Lower bound of six hexagons | [`six_lower`](DiskFullerene/Minimum.lean) |
| Construction attaining six for every boundary length $h \ge 12$ | [`PrimalSplice.upperBound`](DiskFullerene/ConstructionUpper.lean) |
| Uniqueness at equality and the complete theorem | [`equality_iso` and `main_theorem`](DiskFullerene/Main.lean) |
| Pentagon and vertex counts | [`eulerCounts`](DiskFullerene/Map.lean) |

One local classification enumerates the 32,768 simple graphs on six labeled vertices. Its cases are checked by kernel reduction. The boundary length in the main theorem remains an arbitrary parameter. [Finite classification](DiskFullerene/SixTable.lean)

The formal route to the main theorem uses [the chord criterion](DiskFullerene/CoreChord.lean), [the two terminal regions](DiskFullerene/TerminalInterior.lean), [the six-vertex end](DiskFullerene/TerminalCap.lean), and [the strip traversal](DiskFullerene/OrderedTrace.lean). The proofs of intermediate results sometimes differ from the paper.

## Corollary 7

| Result | Lean declaration |
| --- | --- |
| Perfect matching of the six degree-six vertices exactly for $h=12,13$ | [`hexagon_matching_iff`](DiskFullerene/DegreeSets.lean) |
| Connectivity after deletion for every strip length | [`Construction.deletion_connected`](DiskFullerene/Deletion.lean) |
| Deletion for an arbitrary equality map of the chosen order | [`degree_set_subgraph`](DiskFullerene/DegreeSets.lean) |
| Existence of a spherical host and a connected spanning subgraph with one degree $m$ and all other degrees five | [`degree_set_examples`](DiskFullerene/DegreeSets.lean) |

[HexMatching.lean](DiskFullerene/HexMatching.lean) treats the two triples on the canonical labels, with $n=h-12$. A matching pairs adjacent degree-six vertices by a fixed-point-free involution. [Deletion.lean](DiskFullerene/Deletion.lean) counts the remaining degrees and proves that every vertex can reach the pole along retained edges. The walk uses only vertices of the finite construction. [DegreeSets.lean](DiskFullerene/DegreeSets.lean) uses the bijection from Theorem 1 to transfer these results to the faces of a map satisfying the original definition. Its `TwoDegrees` predicate records the order, a symmetric loopless relation contained in the spherical dual, a walk between every pair of vertices, a surviving triangle, and every degree. Planarity follows from the host embedding. The construction gives upper bounds.

The symmetry argument in Corollary 6 is a paper proof. The numerical sample in Table 1 is checked by the separate Python script. Neither is a dependency of the two formal results.

## Reproduce the checks

The project uses Lean 4.34.1 and the standard library bundled with Lean. From this directory run

```sh
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=3 lake env leanchecker -v DiskFullerene
```

The audit checks that `main_theorem` has exactly the declared type and prints the types and axiom dependencies of the numbered results. The final command rechecks the compiled project modules in the Lean kernel. The main theorem and the Corollary 7 declarations above use the same three standard axioms. For example, the main theorem reports

```text
'DiskFullerene.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```
