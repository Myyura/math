# Math

Lean formalizations and computational certificates for graph theory papers. Each project guide links to its verification instructions. The manuscripts are distributed through arXiv.

| Problem | Paper | Lean | Verification |
| --- | --- | --- | --- |
| Distinct cycle lengths | [The asymptotic constant in Erdős’s problem on distinct cycle lengths](erdos-distinct-cycle-lengths/asymptotic-constant/) | [Proofs](erdos-distinct-cycle-lengths/asymptotic-constant/lean/) | [Checks](erdos-distinct-cycle-lengths/asymptotic-constant/verification/) |
| Two-colour crossings | [Two-colour crossing minimization in complete geometric graphs is NP-hard](two-colour-crossing-complete-geometric-graphs/) | [Proofs](two-colour-crossing-complete-geometric-graphs/lean/) | [Checks](two-colour-crossing-complete-geometric-graphs/verification/) |
| Planar degree sequences | [Potentially planar degree sequences: characterization and complexity](potentially-planar-degree-sequences/characterization-and-complexity/) | [Proofs](potentially-planar-degree-sequences/characterization-and-complexity/lean/) | [Checks](potentially-planar-degree-sequences/characterization-and-complexity/verification/) |
| Planar degree sequences | [Planar realizations of degree sequences at the sparse boundary and beyond](potentially-planar-degree-sequences/sparse-boundaries-and-beyond/) | [Proofs](potentially-planar-degree-sequences/sparse-boundaries-and-beyond/equality/lean/AllOrders.lean) | [Checks](potentially-planar-degree-sequences/sparse-boundaries-and-beyond/#reproduction) |
| Planar degree sequences | [Smallest three-connected disk-fullerenes of prescribed boundary length](potentially-planar-degree-sequences/smallest-three-connected-disk-fullerenes/) | [Proofs](potentially-planar-degree-sequences/smallest-three-connected-disk-fullerenes/lean/) | [Checks](potentially-planar-degree-sequences/smallest-three-connected-disk-fullerenes/verification/) |

Each problem has its own directory. When several papers belong to a problem, each paper has a subdirectory with its own `lean/` and `verification/`. The paper guides identify theorem numbers, proof dependencies, and citation information.
