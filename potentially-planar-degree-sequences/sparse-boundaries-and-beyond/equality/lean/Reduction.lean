import Finish
import Medium
import One
import Proof
import HalfBound.ExactFree
import HalfBound.ExactGlue
import HalfBound.ExactMaximum
import SpliceStability

namespace HalfBound.Strict
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Extremal
set_option maxHeartbeats 3000000

def Prepared (h : List ℕ) : Prop :=
  ∃ (N x y w d : ℕ) (s : List ℕ),
    h.length=N+2*x+h.count 4+2*y ∧ x=h.count 3/2 ∧ y=h.count 5/2 ∧
    2≤N ∧ (N=2 → x≤y+1) ∧
    d≤y+(if N=2 then 1 else 0)-x ∧ w≤h.count 4 ∧ (N≤4 → w=h.count 4) ∧
    s.length ≤ payLimit N w d ∧ s.sum+d+(if N=2 then 1 else 0)=3*x+w+y ∧
    ∀ G, 5≤G → Plan s x w y d G → T h ≤ G

def Reduced (h : List ℕ) : Prop :=
  T h ≤ 4 ∨ Prepared h

private theorem from_slots {h : List ℕ}
    (hp : 16 ≤ h.length) (lo : ∀ i ∈ h, 3 ≤ i)
    (sum : h.sum+12=6*h.length) (hg : Graphic h)
    {N v x y d : ℕ} {s : Slots} {r : Multiset ℕ}
    (eq : (h : Multiset ℕ)=((v+2*d)::ₘr)+extrasD (2*x) (h.count 4) (2*y) 0)
    (ord : h.length=N+2*x+h.count 4+2*y) (hx : x=h.count 3/2) (hy : y=h.count 5/2)
    (hn : 2≤N)
    (vol : units s + d + (if N=2 then 1 else 0) = 3*x+h.count 4+y)
    (res : d≤y+(if N=2 then 1 else 0)-x)
    (len : (s.filter (fun e => e.2 != 0)).length ≤ N+1)
    (ex : extras (s.filter (fun e => e.2 != 0)) ≤ 6)
    (pos : d>0 → (s.filter (fun e => e.2 != 0)).length ≤ N-1 ∧
      extras (s.filter (fun e => e.2 != 0)) ≤ 3)
    (small : N≤4 → (s.filter (fun e => e.2 != 0)).length ≤ N)
    (make : ∀ {A B C t}, AllPay s A B C t → MPlan ((v::ₘr) + extrasD A B C t)) :
    Reduced h := by
  have pair : N=2 → x≤y+1 := by
    intro two
    have := strict_pair_bound hp lo sum hg (by omega)
    omega
  obtain ⟨w,lst,hw,hsmall,L,S,lift⟩ := prepare_slots (h.count 4) len ex pos small
  refine .inr ⟨N,x,y,w,d,lst,ord,hx,hy,hn,pair,res,hw,hsmall,L,by omega,?_⟩
  rintro G big ⟨f,t,j,B,C,u,ap,coins,hb,hc,fee⟩
  exact finish_strict hp lo sum big (make (lift _ _ _ _ coins)) eq hw hb hc fee ap

theorem reduce {h : List ℕ}
    (hp : 16 ≤ h.length) (lo : ∀ i ∈ h, 3 ≤ i)
    (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    Reduced h := by
  have pos := strict_positive hp lo sum hg
  by_cases one : h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) = 1
  · exact .inl (one_graph (by omega) lo sum hg one)
  by_cases two : h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) = 2
  · obtain ⟨v,x,y,d,eq,hv,vol,res,ord,hx,hy⟩ := strict_pair hp lo sum hg two
    refine from_slots (s:=[(true,v-1)]) (N:=2) hp lo sum hg eq ord hx hy
      (by decide) ?_ res ?_ ?_ ?_ ?_ (fun pay => pair_paid hv glue_law pay)
    · simp [units]; omega
    all_goals simp [show v-1≠0 by omega,extras]
  obtain ⟨v,r,s,x,y,d,N,pack,eq,vol,res,_,ord,hx,hy,len,ex,positive,small⟩ :=
    strict_allocate hp lo sum hg (by omega)
  have n3 : 3≤N := by omega
  refine from_slots hp lo sum hg eq ord hx hy (by omega)
    ?_ ?_ len ex positive small (fun pay => pack.paid glue_law pay)
  · rw [ite_eq_right (by omega : ¬ N=2), Nat.add_zero]
    exact vol
  · rw [ite_eq_right (by omega : ¬ N=2), Nat.add_zero]
    exact res

end HalfBound.Strict
