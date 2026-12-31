import RevisionReduction
import RevisionRank
import RevisionShape

/-! Discharge the uniform reduction hypothesis in the split-rank proof.
Uniformity includes the negative instances and all off-diagonal pairs.
-/
namespace Recognition.RevisionSeparation
open Reduction RevisionBase RevisionMatching RevisionRank SparseBoundary

theorem family : ReductionFamily := by
  intro k hk
  obtain ⟨roots,bg,len,large,small,size,p⟩ := RevisionShape.shape k hk
  refine ⟨roots,bg,len,large,small,size,?_⟩
  intro w h
  have eq := p w h
  exact ⟨valid_perm eq.symm (valid _ (base_valid _ h)),
    (graphic_perm eq).mp (RevisionReduction.graphic _ h),
    (planaric_perm eq).symm.trans (RevisionReduction.yes _ h)⟩

variable (F : Type*) [Field F] [CharZero F]

/-- Arbitrarily large, graphic, sorted diagonal submatrices of the
sphere-coefficient matrix. No reduction premise remains. -/
theorem lower (N : ℕ) :
    ∃ n a r : ℕ, N ≤ n ∧ 4 ≤ n ∧ 1 ≤ a ∧ a < n ∧
      2^(n.sqrt/520000) ≤ r ∧ r ≤ (K F n a).rank ∧
      ∃ (u : Fin r → Block n a) (v : Fin r → Block n (n-a)),
        Pattern u v ∧ ((K F n a).submatrix u v).rank = r :=
  rank_lower F family N

/-- Only correctness on sorted graphic inputs with sum 6n−12 is used.
The conclusion is restricted to sums of separated products. -/
theorem formulas (N : ℕ) :
    ∃ n a : ℕ, N ≤ n ∧ 4 ≤ n ∧ 1 ≤ a ∧ a < n ∧
      ∀ b : ℕ, ∀ g : Block n a → Fin b → F, ∀ h : Fin b → Block n (n-a) → F,
        (∀ x y, Good (x.val ++ y.val) → K F n a x y = ∑ t, g x t * h t y) →
        2^(n.sqrt/520000) ≤ b := by
  obtain ⟨n,a,r,hn,four,lo,hi,big,_,u,v,p,_⟩ := lower F N
  exact ⟨n,a,hn,four,lo,hi,fun _ g h ok => big.trans (product_lower F p hi.le g h ok)⟩

end Recognition.RevisionSeparation
