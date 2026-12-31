import HalfBound.ExactStripReplay
import HalfBound.ExactWitness

/-! The worked example of Section 7.4, without external input. The first
coordinate of each quadruple is the permutation index in State.order.
Index two moves the third corner to the front. -/
namespace HalfBound.StackCert
open SparseBoundary

private def nine : Code := ⟨1, 1, 1, [
    (0,1,1,1), (0,0,1,1), (2,1,2,2),
    (0,1,0,1), (2,1,1,1), (2,1,1,1)]⟩

private theorem record :
    nine.result.degrees = [8,8,3,4,3,7,3,3,3] ∧ nine.result.cost = 2 := by
  decide +kernel

theorem nine_example : Planaric (oddSecond 9 ++ List.replicate 2 2) ∧ T (oddSecond 9) = 2 := by
  refine ⟨?_,T_oddSecond (by decide) (by decide)⟩
  have chk : verify (oddSecond 9) nine = true := by decide +kernel
  simp only [verify,Bool.and_eq_true] at chk
  have e := List.isPerm_iff.mp chk.2
  have plan := replay nine
  rw [record.2] at plan
  exact (planaric_perm (e.append_right _)).mp plan

#print axioms HalfBound.StackCert.nine_example
end HalfBound.StackCert
