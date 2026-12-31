import TraceDeterminant
import ForestSelection
import Reduction

/-! The polynomial for the rank calculation is the existing tree-weighted
rotation inventory. Its evaluation agrees with the differential expression
under exactly the same Kirchhoff hypothesis as Theorem 2.3. Positivity and
the rank arguments themselves use only the unconditional inventory. -/
namespace Recognition.RevisionRank
open ArithmeticRotation MatrixTreeWeight Reduction SparseBoundary
noncomputable section

def facePolynomial (d : List ℕ) := rowInventory d (rotationWeight d)

theorem eval_eq_H (kirchhoff : TraceDeterminant.KirchhoffExpansion)
    (d : List ℕ) (root : Fin d.length) (positive : ∀ x∈d, 0 < x) (q : ℕ) :
    (facePolynomial d).eval (q : ℤ) = TraceDeterminant.H d root q := by
  rw [TraceDeterminant.H_graph kirchhoff d root positive,TracePolynomial.inventory d positive]
  rfl

local instance {n : ℕ} (G : SimpleGraph (Fin n)) : Finite G.Dart := by
  classical
  infer_instance

private theorem face_coeff (d : List ℕ) (i : ℕ) :
    letI := Fintype.ofFinite (ConnectedRealization d)
    (facePolynomial d).coeff i =
    ∑ G : ConnectedRealization d, ∑ r ∈ @Finset.univ _ (Fintype.ofFinite (Rotation G.val)),
      if exponent G.val r = i then (rotationWeight d G r : ℤ) else 0 := by
  classical
  let := Fintype.ofFinite (ConnectedRealization d)
  simp only [facePolynomial,rowInventory,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro G _
  let := Fintype.ofFinite (Rotation G.val)
  simp [inventory,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,eq_comm]

theorem coefficient_nonneg (d : List ℕ) (i : ℕ) : 0 ≤ (facePolynomial d).coeff i := by
  rw [face_coeff]
  apply Finset.sum_nonneg
  intro G _
  apply Finset.sum_nonneg
  intro r _
  split <;> simp

private theorem row_power (d : List ℕ) (G : ConnectedRealization d) :
    spherePower G.val = d.sum / 2 + 2 - d.length := by
  classical
  have each (i : Fin d.length) : G.val.degree i = d[i.val] := by
    rw [←SimpleGraph.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card]
    exact G.property.2 i
  have twice := G.val.sum_degrees_eq_twice_card_edges
  simp_rw [each] at twice
  have sum : (∑ i : Fin d.length, d[i.val]) = d.sum := by
    rw [←List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [sum,SimpleGraph.edgeFinset_card] at twice
  unfold spherePower
  rw [Nat.card_fin,Nat.card_eq_fintype_card]
  omega

theorem face_degree (d : List ℕ) (positive : ∀ x∈d, 0 < x) :
    (facePolynomial d).natDegree ≤ d.sum / 2 + 2 - d.length := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [face_coeff]
  apply Finset.sum_eq_zero
  intro G _
  apply Finset.sum_eq_zero
  intro r _
  have neighbours (v) : ∃ u, G.val.Adj v u := by
    have pos : 0 < Nat.card {j // G.val.Adj v j} :=
      (G.property.2 v) ▸ positive _ (List.getElem_mem v.isLt)
    obtain ⟨j,h⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨j,h⟩
  have e := exponent_genus G.val r G.property.1 neighbours
  rw [row_power] at e
  exact ite_eq_right (by omega)

/-- On the triangulation line the finite difference in Theorem 2.3 picks
out exactly the coefficient at 2n-4, with a positive factorial factor. -/
theorem coefficient_pos_iff {d : List ℕ} (valid : TableValid d) :
    0 < (facePolynomial d).coeff (2*d.length-4) ↔ Planaric d := by
  obtain ⟨hl,hs,hd⟩ := valid
  have positive (x) (hx : x∈d) : 0 < x := lt_of_lt_of_le (by decide) (hd x hx).1
  have nonempty : d ≠ [] := by intro h; simp [h] at hl
  have e := ForestSelection.tree_weighted_iff_planaric d nonempty positive (by omega)
  change 0 < SphericalTerm.alternating (facePolynomial d) (d.sum / 2 + 2 - d.length) ↔ _ at e
  rw [SphericalTerm.positive_iff _ _ (face_degree d positive),
      show d.sum / 2 + 2 - d.length = 2*d.length-4 by omega] at e
  exact e

end
end Recognition.RevisionRank
