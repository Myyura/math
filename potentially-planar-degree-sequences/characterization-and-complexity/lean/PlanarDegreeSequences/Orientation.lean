import RevisionArithmetic

/-! The unsigned pairs in Theorem 2.3 are enumerated by increasing endpoint
labels. Reorienting any subset multiplies the corresponding incidence
columns by −1. The block determinant is unchanged. -/
namespace Recognition.RevisionArithmetic
open Matrix TraceDeterminant Classical
noncomputable section

theorem reorient {V E R : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] [CommRing R] (B : Matrix V E R) (c : E → R)
    (u : E → R) (signs : ∀ e, u e * u e = 1) :
    let A := B * diagonal u
    (fromBlocks (1+diagonal c) (diagonal c * A.transpose) (-A) 0).det =
      (fromBlocks (1+diagonal c) (diagonal c * B.transpose) (-B) 0).det := by
  intro A
  let D := diagonal (Sum.elim u (fun _ : V => (1 : R)))
  let L := fromBlocks (1+diagonal c) (diagonal c * A.transpose) (-A) 0
  let K := fromBlocks (1+diagonal c) (diagonal c * B.transpose) (-B) 0
  have sq : D * D = 1 := by
    rw [diagonal_mul_diagonal]
    refine Eq.trans ?_ diagonal_one
    congr 1
    funext i
    cases i <;> simp [signs]
  have conj : L = D * K * D := by
    ext i j
    unfold D
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    cases i with
    | inl a =>
      cases j with
      | inl b =>
        by_cases h : a = b
        · subst b
          simp only [L,K,fromBlocks_apply₁₁,Sum.elim_inl]
          rw [mul_right_comm,signs,one_mul]
        · simp [L,K,one_apply,h]
      | inr b =>
        simp only [L,K,A,fromBlocks_apply₁₂,diagonal_mul,transpose_apply,mul_diagonal,
          Sum.elim_inl,Sum.elim_inr,mul_one]
        ac_rfl
    | inr a =>
      cases j with
      | inl b => simp [L,K,A,Matrix.mul_diagonal]
      | inr b => simp [L,K]
  change L.det = K.det
  rw [conj,det_mul,det_mul,mul_right_comm,← det_mul D D,sq,det_one,one_mul]

theorem oriented_expansion {n : Nat} (root : Fin n) {R : Type*} [CommRing R]
    (c : Pair n → R) (flip : Pair n → Bool) :
    let B : Matrix {v : Fin n // v ≠ root} (Pair n) R := MatrixTreeWeight.reducedIncidence root
    let A := B * diagonal (fun e => if flip e then (-1 : R) else 1)
    (fromBlocks (1+diagonal c) (diagonal c * A.transpose) (-A) 0).det =
      ∑ T ∈ MatrixTreeWeight.trees (⊤ : SimpleGraph (Fin n)),
      ∏ e, if selected T e then c e else 1+c e := by
  classical
  intro B A
  exact (reorient B c (fun e => if flip e then (-1 : R) else 1)
    (fun e => by cases flip e <;> simp)).trans (expansion root c)

end
end Recognition.RevisionArithmetic
