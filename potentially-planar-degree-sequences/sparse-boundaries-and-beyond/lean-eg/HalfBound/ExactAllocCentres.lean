import HalfBound.ExactAllocSeven
import HalfBound.ExactSmallWeights
import HalfBound.Allocation

namespace HalfBound
open Multiset SparseBoundary
set_option maxHeartbeats 3000000

namespace ExactAlloc

/-- A three is inserted in each of two or three different faces. -/
def Centres (r : Multiset ℕ) (α U : ℕ) : Prop :=
  ∃ s, (FlexPack (r + Multiset.replicate (2+α) 3) s ∨
    SevenPack (r + Multiset.replicate (2+α) 3) s) ∧ s.length ≤ 9 ∧ units s = U

theorem three_centres {a b c U : ℕ} (vol : a+b+c = 12+2*U)
    (a4 : 4 ≤ a) (b4 : 4 ≤ b) (c4 : 4 ≤ c)
    (aU : a≤U) (bU : b≤U) (cU : c≤U) :
    Centres (([a,b,c] : List ℕ) : Multiset ℕ) 0 U := by
  obtain ⟨ab,ac,bc,ea,eb,ec⟩ := k3_weights (U:=U) (a:=a-4) (b:=b-4) (c:=c-4)
    (by omega) (by omega) (by omega) (by omega)
  have tr := (((FlexTrace.start.grow.ab ab).ac ac).bc bc).grow
  rw [show 2+1+ab+ac+1=a by omega,show 2+1+ab+bc+1=b by omega,
    show 3+ac+bc+1=c by omega] at tr
  refine ⟨_, .inl ⟨_,_,_,_,_,_,_,tr,?_⟩,by simp,?_⟩
  · simp [Multiset.replicate_succ,Multiset.cons_swap,Multiset.add_cons]
  · simp [units]; omega

theorem four_centres {a b c d U : ℕ} (vol : a+b+c+d = 18+2*U)
    (a5 : 5 ≤ a) (b5 : 5 ≤ b) (c4 : 4 ≤ c) (d4 : 4 ≤ d)
    (aU : a≤U) (bU : b≤U) (cU : c≤U) (dU : d≤U) :
    Centres (([a,b,c,d] : List ℕ) : Multiset ℕ) 0 U := by
  obtain ⟨ab,ac,ad,bc,bd,cd,ea,eb,ec,ed⟩ :=
    k4_weights (U:=U) (a:=a-5) (b:=b-5) (c:=c-4) (d:=d-4)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have fr := (((FlexTrace.start.grow.ab ad).ac bd).bc ab).cross cd
  have tr := ((fr.ac ac).bc bc).grow
  rw [show 2+1+ad+bd+1+cd=d by omega,show 2+1+ad+ab+1+ac+1=a by omega,
      show 3+bd+ab+1+bc+1=b by omega,show 3+cd+ac+bc+1=c by omega] at tr
  refine ⟨_, .inl ⟨_,_,_,_,_,_,_,tr,?_⟩,by simp,?_⟩
  · simp [Multiset.replicate_succ,Multiset.cons_swap,Multiset.add_cons]
  · simp [units]; omega

theorem seven_centres {a b c d U : ℕ} (vol : a+b+c+d = 21+2*U)
    (a6 : 6 ≤ a) (b5 : 5 ≤ b) (c5 : 5 ≤ c) (d5 : 5 ≤ d)
    (aU : a≤U) (bU : b≤U) (cU : c≤U) (dU : d≤U) :
    Centres (([a,b,c,d] : List ℕ) : Multiset ℕ) 1 U := by
  obtain ⟨ab,ac,ad,bc,bd,cd,ea,eb,ec,ed⟩ :=
    k4_weights (U:=U) (a:=a-6) (b:=b-5) (c:=c-5) (d:=d-5)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_,.inr ⟨ab,ac,ad,bc,bd,cd,?_,rfl⟩,by simp,?_⟩
  · rw [show 6+ab+ac+ad=a by omega,show 5+ab+bc+bd=b by omega,
        show 5+ac+bc+cd=c by omega,show 5+ad+bd+cd=d by omega]
    simp [Multiset.replicate_succ,Multiset.cons_swap,Multiset.add_cons]
  · simp [units]; omega

theorem five_centres {a b c d e U : ℕ} (vol : a+b+c+d+e = 24+2*U)
    (a6 : 6 ≤ a) (b6 : 6 ≤ b) (c4 : 4 ≤ c) (d4 : 4 ≤ d) (e4 : 4 ≤ e)
    (aU : a≤U) (bU : b≤U) (cU : c≤U) (deU : d+e ≤ U+8) :
    Centres (([a,b,c,d,e] : List ℕ) : Multiset ℕ) 0 U := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,ea,eb,ec,ed,ee⟩ :=
    k5_weights (U:=U) (a:=a-6) (b:=b-6) (c:=c-4) (d:=d-4) (e:=e-4)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have fr := (((FlexTrace.start.grow.ab ad).ac bd).bc ab).cross cd
  have nx := (((fr.ac ac).bc bc).rotate).cross ce
  have tr := ((nx.ac ae).bc be).grow
  rw [show 2+1+ad+bd+1+cd=d by omega,show 2+1+ad+ab+1+ac+1+ae+1=a by omega,
      show 3+bd+ab+1+bc+1+be+1=b by omega,show 3+cd+ac+bc+1+ce=c by omega,
      show 3+ce+ae+be+1=e by omega] at tr
  refine ⟨_, .inl ⟨_,_,_,_,_,_,_,tr,?_⟩,by simp,?_⟩
  · simp [Multiset.replicate_succ,Multiset.cons_swap,Multiset.add_cons]
  · simp [units]; omega

end ExactAlloc
end HalfBound

