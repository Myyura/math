import BoundaryOrders
import BoundaryCosts
import PartitionOutputs
import DiskOrderCosts
import SeamExamples
import RowRecognition
import MidpointResult
import CompactBoundaryMarks
import EliminationResult

/-! Additional checks for the independent recognition paper.
See also AuditDirect.lean and ../lean-revision/Audit.lean. -/
open Recognition

-- Section 2
#print axioms RowRecognition.trace_planaric
#print axioms RowRecognition.interval_iff
#print axioms BoundaryOrders.Steps.trace
#print axioms BoundaryOrders.reachable
#print axioms BoundaryOrders.finish
#print axioms BoundaryOrders.all_orders
#print axioms BoundaryOrders.exponential_orders
#print axioms MidpointResult.middle_nonplanaric
#print axioms MidpointResult.no_affine_characterization

-- The two encodings in the overview of Section 4
#print axioms BoundaryCosts.field_round_trip
#print axioms BoundaryCosts.literal_width
#print axioms BoundaryCosts.prefix_width
#print axioms CompactBoundary.record_width
#print axioms CompactBoundary.compact_catalogue

-- Corollary 4.3
#print axioms PartitionOutputs.Growth.planar
#print axioms PartitionOutputs.grow
#print axioms PartitionOutputs.output
#print axioms PartitionOutputs.row_injective
#print axioms PartitionOutputs.lower
#print axioms PartitionOutputs.enumerated

-- Proposition 4.4, concrete orders and the passage to prefix records
#print axioms RingOrder.sweep_faces
#print axioms RingOrder.full
#print axioms RingOrder.ordered
#print axioms RingOrder.two_levels
#print axioms RingOrder.active_card
#print axioms RingOrder.counter_bound
#print axioms RingOrder.ring_order
#print axioms TriangleOrder.mixed_bound
#print axioms SeamOrder.mixed_weight
#print axioms SeamOrder.mixed_count
#print axioms SeamOrder.mixed_occurrences
#print axioms DiskOrderCosts.ring_corners
#print axioms DiskOrderCosts.cyclic
#print axioms DiskOrderCosts.triangular

-- Alternative argument for a prescribed seam
#print axioms SeamOrder.at_cut
#print axioms SeamOrder.stable
#print axioms SeamOrder.prescribed
#print axioms SeamExamples.cycle_fee
#print axioms SeamExamples.triangle_fee
#print axioms SeamExamples.cyclic
#print axioms SeamExamples.triangular

-- Appendix A
#print axioms EliminationResult.encode_extends
#print axioms EliminationResult.decode_induced
#print axioms EliminationResult.encode_stacked
#print axioms EliminationResult.compile_polynomial
