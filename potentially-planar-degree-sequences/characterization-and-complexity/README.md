# Potentially planar degree sequences: characterization and complexity

Zhe Zhang and Renwen Tian · Lean 4.34.1 · [arXiv:2611.32060](https://arxiv.org/abs/2611.32060)

This directory contains the Lean proofs and computational checks for the separate recognition paper. The [theorem index](lean/) follows the paper's numbering. The [verification guide](verification/) gives the build commands, audit logs and independent finite checks.

| Question | Lean entry points |
| --- | --- |
| How do nineteen rounds give a linear-size reduction? | [Reduction](lean/packages/planarity/RevisionReduction.lean) and [cost](lean/packages/planarity/RevisionCost.lean) |
| Which coefficient detects a planar realization? | [Arithmetic criterion](lean/packages/planarity/RevisionArithmetic.lean) and [rank bound](lean/packages/planarity/RevisionSeparation.lean) |
| How does the algorithm construct a realization? | [Labelled output](lean/packages/planarity/WireOutput.lean) and [enumeration](lean/packages/planarity/ListingResult.lean) |
| Which partial drawings can a completion distinguish? | [Disk compatibility](lean/packages/planarity/RevisionDisk.lean) and [encoding costs](lean/packages/planarity/DiskOrderCosts.lean) |
| Does a prescribed budget of twos suffice? | [Budget calculation](lean/PlanarDegreeSequences/BudgetFlow.lean) and [complexity](lean/PlanarDegreeSequences/FixedComplexity.lean) |

The [sparse paper](../sparse-boundaries-and-beyond/) determines the worst-case budget and its equality cases. For the earlier [combined preprint](https://arxiv.org/abs/2611.32060v2), use the [archived companion](https://github.com/Myyura/math/tree/5c4c065bdb78477948b1d393f894eed2cc6b5653/potentially-planar-degree-sequences/characterization-and-complexity).

[Third-party sources and licenses](lean/THIRD_PARTY.md) · [Source checksums](SHA256SUMS)
