# Planar degree sequences

Zhe Zhang and Renwen Tian

## [Potentially planar degree sequences: characterization and complexity](characterization-and-complexity/)

Can a given list be realized by a simple planar graph? We give two exact criteria, prove strong NP-completeness by a linear-size reduction and, when possible, construct a realization in $O(L)+2^{O(\sqrt n)}$ time for an $L$-bit input of length $n$. The reduction also gives a rank lower bound for the arithmetic criterion.

[Preprint record](https://arxiv.org/abs/2611.32060) · [Lean theorem index](characterization-and-complexity/lean/) · [Verification](characterization-and-complexity/verification/)

## [Planar realizations of degree sequences at the sparse boundary and beyond](sparse-boundaries-and-beyond/)

How many twos must be appended to obtain a simple planar realization of a graphic list? For length $p\ge4$, minimum degree at least three and sum $6p-12$, the largest minimum is $\lfloor(p-4)/2\rfloor$, except at $p=7$, where it is two. We classify every maximizer, prove stability and give an optimal deterministic one-pass space bound in the sparse range.

[All orders](sparse-boundaries-and-beyond/equality/lean/AllOrders.lean) · [Direct proof from order 70](sparse-boundaries-and-beyond/equality/lean/Direct.lean) · [Verification](sparse-boundaries-and-beyond/#reproduction)

The two papers develop different questions from [arXiv:2611.32060v2](https://arxiv.org/abs/2611.32060v2). The [combined version's proof index and checks](https://github.com/Myyura/math/tree/5c4c065bdb78477948b1d393f894eed2cc6b5653/potentially-planar-degree-sequences/characterization-and-complexity) retain its original numbering.

## [Smallest Three-Connected Disk-Fullerenes of Prescribed Boundary Length](smallest-three-connected-disk-fullerenes/)

How few hexagons can a three-connected cubic plane graph have if its outer face has length $h$ and every inner face is a pentagon or a hexagon? For every $h\ge 12$, the minimum is six, and exactly one graph up to isomorphism attains it. This proves a conjecture of Deza, Dutour Sikirić and Shtogrin. The extremal graph has $h+6$ pentagons and $2h+22$ vertices. In the dual triangulation, the same minimum is the least $s$ for which the degree sequence $(h,5^{h+6},6^s)$ occurs, with exponents denoting multiplicities.

[Lean proof of the extremal theorem](smallest-three-connected-disk-fullerenes/lean/) · [Computational checks](smallest-three-connected-disk-fullerenes/verification/)

[Original companion at the imported revision](https://github.com/Myyura/potentially-planar-degree-sequences/tree/ddb72141b0213cb76aac867a8d0331542ac34053)
