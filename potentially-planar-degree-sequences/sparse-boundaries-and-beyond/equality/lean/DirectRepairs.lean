import SparseBoundary.SevenTight
import SparseBoundary.GraphCliqueSum
import SparseBoundary.FanPlanar

namespace SparseBoundary.DirectRepairs
open Graph

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- On the pentagonal bipyramid, delete the spoke 12 and add
    a two-edge path parallel to 02, with the same equatorial endpoint. -/
theorem bipyramid_spoke : Planaric [6,4,4,4,4,4,4,2] := by
  let G := (SevenTight.realization.eraseEdge 1 2).parallelPath 0 2
  have pl : G.Planar := by
    apply degree_two_extension SevenTight.planar 0 2 (by decide)
    · intro i j
      simp only [G,parallelPath,adjoin_adj,incident,Fin.cases_succ,erase_adj,eraseRel,Bool.and_eq_true]
      exact And.left
    · apply Fin.cases
      · simp
      · intro y; simp [G,parallelPath,incident,pairRow]
        rintro (rfl|rfl) <;> decide
  apply (planaric_perm (d:=[2,6,4,4,4,4,4,4]) (by decide)).mp
  exact ⟨G, by unfold Realizes; decide +kernel, pl⟩

/-- Glue a tetrahedron to the existing edge ab, retaining ab. -/
private def glue (G : Graph n) (a b : Fin n) : Graph (n+2) :=
  adjoinRow (Fin.cases true (pairRow a b)) (G.parallelPath a b)

private theorem glue_planar {G : Graph n} (hp : G.Planar) {a b : Fin n}
    (he : G.adj a b = true) : (glue G a b).Planar := by
  apply clique_sum_edge hp a b he
  · intro i j
    simp [glue,parallelPath,incident]
  · intro x
    refine Fin.cases ?_ (fun v => ?_) x
    · intro _ v; simp [glue,incident,pairRow]
    · refine Fin.cases ?_ (fun y => ?_) v
      · intro _ v
        simp only [glue,parallelPath,adjoin_adj,incident,Fin.cases_succ,Fin.cases_zero,
          pairRow,Bool.or_eq_true,beq_iff_eq]
        exact id
      · intro hv; simp at hv; omega

/-- Cone over three triangles in a chain. In the middle tetrahedron
    vertex 0 is the apex and 1,2 are the two articulation vertices
    of the chain after removing the apex. -/
theorem triangle_chain : Planaric [7,5,5,3,3,3,3,3] := by
  let K : Graph 4 := ⟨63⟩
  have hp : K.Planar := Fan.two_apex_path_planar (by unfold Fan.TwoApexPath; decide)
  have p : (glue K 0 1).Planar := glue_planar hp (by decide)
  have q : (glue (glue K 0 1) 2 4).Planar := glue_planar p (by decide +kernel)
  apply (planaric_perm (d:=[3,3,3,3,7,5,5,3]) (by decide)).mp
  exact ⟨glue (glue K 0 1) 2 4, by unfold Realizes; decide +kernel, q⟩

end SparseBoundary.DirectRepairs

#print axioms SparseBoundary.DirectRepairs.bipyramid_spoke
#print axioms SparseBoundary.DirectRepairs.triangle_chain
