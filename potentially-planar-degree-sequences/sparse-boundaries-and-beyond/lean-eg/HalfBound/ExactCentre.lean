import HalfBound.ExactRealize
import HalfBound.ExactAllocSeven
import HalfBound.ExactSeven
import HalfBound.ExactStrip
import Mathlib.Tactic.FinCases

namespace HalfBound
open SparseBoundary SparseBoundary.Graph

theorem mixed_patches : MixedPatches :=
  fun hp he x b y t ok => exactPatch hp he x b y t ok

namespace Mixed

set_option maxHeartbeats 2800000
set_option maxRecDepth 3000

theorem seven {t s A B C T} (p : SevenPack t s) (sp : StripSpend s A B C T) :
    Receipt (t + extrasD A B C T) := by
  obtain ⟨ab,ac,ad,bc,bd,cd,rfl,rfl⟩ := p
  obtain ⟨q1,_,_,_,_,o1,r1,rfl,e1⟩ := spend_head sp
  obtain ⟨q2,_,_,_,_,o2,r2,rfl,e2⟩ := spend_head r1
  obtain ⟨q3,_,_,_,_,o3,r3,rfl,e3⟩ := spend_head r2
  obtain ⟨q4,_,_,_,_,o4,r4,rfl,e4⟩ := spend_head r3
  obtain ⟨q5,_,_,_,_,o5,r5,rfl,e5⟩ := spend_head r4
  obtain ⟨q6,_,_,_,_,o6,r6,rfl,e6⟩ := spend_head r5
  cases r6
  let w0 := Reserved.start sevenBase sevenPlanar
  let w1 := w0.pay (u:=2) (v:=3) (sevenEdge 2 3 (by decide) (by decide) (by decide)) (by trivial) q6 o6 true
  let w2 := w1.pay (u:=1) (v:=3) (sevenEdge 1 3 (by decide) (by decide) (by decide)) (by simp [w1,w0,Reserved.pay,Reserved.start,spare]) q5 o5 true
  let w3 := w2.pay (u:=1) (v:=2) (sevenEdge 1 2 (by decide) (by decide) (by decide)) (by simp [w2,w1,w0,Reserved.pay,Reserved.start,spare]) q4 o4 true
  let w4 := w3.pay (u:=0) (v:=3) (sevenEdge 0 3 (by decide) (by decide) (by decide)) (by simp [w3,w2,w1,w0,Reserved.pay,Reserved.start,spare]) q3 o3 true
  let w5 := w4.pay (u:=0) (v:=2) (sevenEdge 0 2 (by decide) (by decide) (by decide)) (by simp [w4,w3,w2,w1,w0,Reserved.pay,Reserved.start,spare]) q2 o2 true
  let w6 := w5.pay (u:=0) (v:=1) (sevenEdge 0 1 (by decide) (by decide) (by decide)) (by simp [w5,w4,w3,w2,w1,w0,Reserved.pay,Reserved.start,spare]) q1 o1 true
  refine ⟨7,w6,?_⟩
  have ds : w6.d = ![6+q3.gain true+q2.gain true+q1.gain true,
      5+q5.gain true+q4.gain true+q1.gain true, 5+q6.gain true+q4.gain true+q2.gain true,
      5+q6.gain true+q5.gain true+q3.gain true, 3, 3, 3] := by
    funext i
    simp only [w6,w5,w4,w3,w2,w1,w0,Reserved.pay,Reserved.start,sevenDegree]
    fin_cases i <;> rfl
  rw [ds,← e1,← e2,← e3,← e4,← e5,← e6]
  change _ + (0 + q6.rest true + q5.rest true + q4.rest true + q3.rest true +
    q2.rest true + q1.rest true) = _
  simp only [add_assoc,show extrasD 0 0 0 0=0 by simp [extrasD],zero_add]
  congr 1
  rw [show (Finset.univ : Finset (Fin 7)).val =
      (([0,1,2,3,4,5,6] : List (Fin 7)) : Multiset (Fin 7)) by
    simp only [Fin.univ_succ]
    rfl]
  simp only [Nat.add_comm,Nat.add_assoc]
  rfl

end Mixed

theorem SevenPack.realize {t s A B C T} (p : SevenPack t s)
    (use : StripSpend s A B C T)
    (d : List ℕ) (eq : (d : Multiset ℕ) = t + extrasD A B C T) : Planaric d :=
  (Mixed.seven p use).planar mixed_patches d eq

end HalfBound
