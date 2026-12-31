import TraceDeterminant

/-!
A direct expansion of the article's block determinant. Its first block of
rows splits into a diagonal part and an incidence part. A choice of one part
at each row is a simple graph on the labels. The argument is over a
commutative ring and does not invert the polynomials 1+c(e).
-/
namespace Recognition.RevisionExpansion
open Matrix TraceDeterminant Classical
noncomputable section
variable {R : Type*} [CommRing R] {E V : Type} [Fintype E] [DecidableEq E]
  [Fintype V] [DecidableEq V]

private def term (B : Matrix V E R) (e : E) (j : E ⊕ V) (b : Bool) : R :=
  match j with
  | .inl f => if b then 0 else if e = f then 1 else 0
  | .inr v => if b then B v e else 0

private def masked (B : Matrix V E R) (a : E → Bool) :=
  let D := diagonal (fun e => if a e then (1 : R) else 0)
  fromBlocks (1-D) (D * B.transpose) (-B) 0

omit [Fintype V] [DecidableEq V] in
private theorem selected_row (B : Matrix V E R) (a : E → Bool) (e : E) (j : E ⊕ V) :
    masked B a (.inl e) j = term B e j (a e) := by
  rcases j with f|v
  · cases h : a e <;> simp [masked,term,one_apply,diagonal_apply,h]
  · cases h : a e <;> simp [masked,term,Matrix.diagonal_mul,h]

private def weight (c : E → R) (e : E) (b : Bool) := if b then c e else 1+c e

omit [Fintype V] [DecidableEq V] in
private theorem expand_row (B : Matrix V E R) (c : E → R) (e : E) (j : E ⊕ V) :
    fromBlocks (1+diagonal c) (diagonal c * B.transpose) (-B) 0 (.inl e) j =
      ∑ b, weight c e b * term B e j b := by
  rcases j with f|v
  · by_cases he : e = f <;> simp [term,weight,he,one_apply]
  · simp [term,weight,Matrix.diagonal_mul]

private theorem by_rows {N : Type} [Fintype N] [DecidableEq N] (A : Matrix N N R) :
    A.det = ∑ σ : Equiv.Perm N, ((σ.sign : ℤ) : R) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose A,Matrix.det_apply']
  rfl

private theorem expand (B : Matrix V E R) (c : E → R) :
    (fromBlocks (1+diagonal c) (diagonal c * B.transpose) (-B) 0).det =
      ∑ a : E → Bool, (∏ e, weight c e (a e)) * (masked B a).det := by
  simp only [by_rows,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (E → Bool)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum_type]
  simp_rw [expand_row]
  rw [Fintype.prod_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib,Fintype.prod_sum_type]
  simp only [selected_row]
  have bottom (v : V) : masked B a (.inr v) (σ (.inr v)) =
      fromBlocks (1+diagonal c) (diagonal c * B.transpose) (-B) 0 (.inr v) (σ (.inr v)) := by
    cases σ (.inr v) <;> rfl
  simp_rw [bottom]
  ac_rfl

theorem graph_expansion {n : Nat} (root : Fin n) (c : Pair n → R) :
    let B : Matrix {v : Fin n // v ≠ root} (Pair n) R := MatrixTreeWeight.reducedIncidence root
    blockDet root c = ∑ T : SimpleGraph (Fin n),
      let D := diagonal (fun e => if selected T e then (1 : R) else 0)
      (∏ e, if selected T e then c e else 1+c e) *
        (fromBlocks (1-D) (D * B.transpose) (-B) 0).det := by
  intro B
  obtain ⟨φ,correct⟩ := selection_bijection n
  unfold blockDet
  rw [expand]
  refine Finset.sum_equiv φ (fun _ => by simp) ?_
  intro a _
  simp only [weight,masked,correct]
  rfl

end
end Recognition.RevisionExpansion
