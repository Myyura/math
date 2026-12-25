# Planar graph realizations and disk-fullerenes

Two papers by Zhe Zhang and Renwen Tian study which degree sequences planar graphs can realize. The first treats arbitrary sequences. The second uses planar duality to study an extremal family of triangulations.

## [Potentially planar degree sequences: characterization and complexity](characterization-and-complexity/)

Hakimi asked which integer sequences occur as the vertex degrees of a simple planar graph. One characterization uses an interval rule that tracks residual degrees along a disk boundary. A second gives a finite-difference test in the degrees alone. A pair of 13-vertex triangulations shows why simultaneous affine inequalities in the sorted degrees cannot suffice. Their degree sequences have a graphic midpoint with no planar realization.

Recognition is strongly NP-complete even for graphic sequences of length $n$ with minimum degree at least three and sum $6n-12$. A deterministic algorithm constructs a realization when one exists in $O(L)+2^{O(\sqrt{n})}$ time on an $L$-bit input. For positive graphic sequences with $\ell$ ones, the paper classifies every exception at the first two even sums beyond the sparse bound of Bar-Noy et al. At the first of these sums, $4n-2-2\ell$, the sole exception is $(4,4,4,4,4,2)$.

[Preprint on arXiv](https://arxiv.org/abs/2611.32060) · [Lean proofs by theorem](characterization-and-complexity/lean/) · [Computational checks](characterization-and-complexity/verification/)

## [Smallest Three-Connected Disk-Fullerenes of Prescribed Boundary Length](smallest-three-connected-disk-fullerenes/)

How few hexagons can a three-connected cubic plane graph have if its outer face has length $h$ and every inner face is a pentagon or a hexagon? For every $h\ge 12$, the minimum is six, and exactly one graph up to isomorphism attains it. This proves a conjecture of Deza, Dutour Sikirić and Shtogrin. The extremal graph has $h+6$ pentagons and $2h+22$ vertices. In the dual triangulation, the same minimum is the least $s$ for which the degree sequence $(h,5^{h+6},6^s)$ occurs, with exponents denoting multiplicities.

[Lean proof of the extremal theorem](smallest-three-connected-disk-fullerenes/lean/) · [Computational checks](smallest-three-connected-disk-fullerenes/verification/)

[Original companion at the imported revision](https://github.com/Myyura/potentially-planar-degree-sequences/tree/ddb72141b0213cb76aac867a8d0331542ac34053)
