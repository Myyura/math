import RevisionExpansion
import RevisionTree
import RevisionRankCoefficient

/-! Theorem 2.3, including the denominator-cleared tree expansion.
The equality holds for all multivariate edge weights over ℤ. -/
namespace Recognition.RevisionArithmetic
open Classical TraceDeterminant Matrix
noncomputable section

theorem expansion {R : Type*} [CommRing R] {n : Nat} (root : Fin n) (c : Pair n → R) :
    blockDet root c = ∑ T ∈ MatrixTreeWeight.trees (⊤ : SimpleGraph (Fin n)),
      ∏ e, if selected T e then c e else 1+c e := by
  refine (RevisionExpansion.graph_expansion root c).trans ?_
  conv_rhs => rw [MatrixTreeWeight.trees,Finset.sum_filter]
  refine Finset.sum_equiv (Equiv.refl _) (fun _ => by simp) ?_
  intro T _
  have e := RevisionTree.det_ring R root T

  refine (congrArg (fun a : R => (∏ e, if selected T e then c e else 1+c e) * a) e).trans ?_
  by_cases h : T.IsTree <;> simp only [Equiv.refl_apply,h,le_top,true_and,ite_true,ite_false,mul_one,mul_zero]
  rfl

theorem kirchhoff : KirchhoffExpansion := fun _ root _ c => expansion root c

/-- The matrix expression in the paper gives the evaluation of the
polynomial used for the split-rank calculation at every natural q. -/
theorem evaluation (ds : List Nat) (root : Fin ds.length)
    (pos : ∀ k ∈ ds, 0 < k) (q : Nat) :
    (RevisionRank.facePolynomial ds).eval (q : ℤ) = H ds root q :=
  RevisionRank.eval_eq_H kirchhoff ds root pos q

theorem criterion (ds : List Nat) (root : Fin ds.length)
    (pos : ∀ k ∈ ds, 0 < k) (dense : 2*ds.length ≤ ds.sum) :
    let f := ds.sum/2 + 2 - ds.length
    SparseBoundary.Planaric ds ↔
      0 < ∑ q ∈ Finset.Icc 1 f, (-1 : ℤ)^(f-q) * f.choose q * H ds root q :=
  (TraceDeterminant.criterion kirchhoff ds root pos dense).symm

end
end Recognition.RevisionArithmetic
