import PlanarDegreeSequences

/-! Main declarations in order of appearance in the recognition manuscript. -/
open Recognition

-- Theorem 1.1, both serialization conventions and the polynomial work bound
#print axioms RevisionReduction.promised
#print axioms RevisionReduction.size
#print axioms RevisionCost.compile_value
#print axioms RevisionCost.compile_work
#print axioms RevisionCost.polynomial_work
#print axioms RevisionCost.restricted
#print axioms RevisionCost.reduction
#print axioms RawVerifierResult.positive_certificate
#print axioms RawVerifierResult.wire_work

-- Theorem 2.3, signed determinant through the exact graph coefficient
#print axioms RevisionExpansion.graph_expansion
#print axioms RevisionTree.minor_square
#print axioms RevisionTree.det_ring
#print axioms RevisionArithmetic.kirchhoff
#print axioms RevisionArithmetic.oriented_expansion
#print axioms RevisionArithmetic.criterion
#print axioms RevisionArithmetic.evaluation

-- Lemmas 3.1–3.3
#print axioms RevisionBase.q_valid
#print axioms RevisionBase.separated
#print axioms RevisionConstruction.forward
#print axioms RevisionFlow.euler
#print axioms RevisionFlow.rigid_edges
#print axioms RevisionFlow.propagation
#print axioms RevisionFlow.endpoints
#print axioms RevisionFlow.owners
#print axioms RevisionFlow.load
#print axioms RevisionFlow.converse
#print axioms RevisionReduction.bins
#print axioms StellationResult.planaric_iff_exact
#print axioms Layers.reverse_step
#print axioms RevisionTests.extend_tests
#print axioms RevisionTests.peel
#print axioms RevisionMatching.decode
#print axioms RevisionMatching.planar_iff
#print axioms RevisionMatching.stacked
#print axioms RevisionMatching.linear
#print axioms RevisionConnectivity.connected
#print axioms RevisionMatching.three_connected
#print axioms RevisionShape.item_degree
#print axioms RevisionShape.common
#print axioms RevisionShape.fixed_support
#print axioms RevisionShape.support_bound

-- Corollary 3.4
#print axioms RevisionRank.coefficient_pos_iff
#print axioms RevisionSeparation.family
#print axioms RevisionRank.rank_upper
#print axioms RevisionSeparation.lower
#print axioms RevisionSeparation.formulas
#print axioms RevisionRank.middle_rank

-- Proposition 4.4
#print axioms RevisionDisk.Cycle.all_turns
#print axioms RevisionDisk.Cycle.seam_iff
#print axioms RevisionDisk.Cycle.aligned_edges
#print axioms RevisionDisk.Cycle.planar
#print axioms RevisionDisk.Cycle.degrees_eq
#print axioms RevisionDisk.Cycle.graph_family
#print axioms RevisionDisk.Cycle.graph_exponential
#print axioms RevisionDisk.Cycle.pending_eq
#print axioms RevisionDisk.Cycle.states_lower
#print axioms RevisionDisk.profile_rule
#print axioms RevisionDisk.compatible_iff
#print axioms RevisionDisk.target_stacked
#print axioms RevisionDisk.stacked_states

-- Proposition 5.1 and the extremal table
#print axioms RevisionClique.characterization
#print axioms RevisionThreeTree.identification
#print axioms RevisionThreeTree.certificates
#print axioms RevisionThreeTree.reductions
#print axioms RevisionThreeTree.recognizes
#print axioms StackedTable.Revision.amgm_bound
#print axioms RevisionThreeTree.complexity
#print axioms RevisionThreeTree.fixed_types
#print axioms RevisionThreeTree.sparse
#print axioms RevisionThreeTree.logarithmic
#print axioms RevisionDisk.support_bounds
#print axioms RevisionDisk.row_mem
#print axioms RevisionDisk.table_lower
#print axioms RevisionDisk.table_exponent
#print axioms RevisionDisk.sqrt_lower

-- Theorem 5.2, with the revised source
#print axioms PlanarDegreeSequences.FixedBudget.within_budget_iff
#print axioms PlanarDegreeSequences.FixedBudget.yes_minimum
#print axioms PlanarDegreeSequences.FixedCost.source_spec
#print axioms PlanarDegreeSequences.FixedComplexity.linear_order
#print axioms PlanarDegreeSequences.FixedComplexity.promised
#print axioms PlanarDegreeSequences.FixedComplexity.budget_certificate
#print axioms PlanarDegreeSequences.FixedComplexity.divisible
#print axioms PlanarDegreeSequences.FixedComplexity.strong_np_complete

-- Appendix A
#print axioms EliminationResult.uncoloured_iff
