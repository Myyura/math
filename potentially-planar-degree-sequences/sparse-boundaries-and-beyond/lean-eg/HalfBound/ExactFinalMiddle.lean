import HalfBound.ExactMaximum
import HalfBound.ExactFree
import HalfBound.ExactGlue
import HalfBound.ExactCompletion
import HalfBound.ExactGroups
import HalfBound.ExactScreen
import HalfBound.ExactLow
import HalfBound.ExactLater

/-!
# From finite checks to the bound on every remaining graphic list

The two inputs below are propositions about explicit finite lists. The
instantiation with checked data is in FiniteChecks.Final. No computation
is required in this module.
-/
namespace HalfBound
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Extremal StackCert
set_option maxHeartbeats 3000000

private theorem base_est {h : List ℕ} {x : ℕ}
    (plan : MPlan ((h : Multiset ℕ) + Multiset.replicate x 2)) : T h ≤ x := by
  unfold T
  apply Nat.sInf_le (s:={n : ℕ | Budget.Feasible h 0 n})
  change Budget.Feasible h 0 x
  simp only [Budget.Feasible,List.replicate_zero,List.append_nil]
  apply plan.out
  rw [←Multiset.coe_add,Multiset.coe_replicate, add_comm]

private theorem from_slots {keys : List Key} (check : Screened keys)
    (covered : GroupsCovered keys) {h : List ℕ}
    (hp : 32 ≤ h.length) (lo : ∀ i ∈ h, 3 ≤ i)
    (sum : h.sum+12=6*h.length) (hg : Graphic h) (few : h.length-h.count 3 ≤ 105)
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
    T h ≤ (h.length-4)/2 := by
  have pair : N=2 → x≤y+1 := by
    intro two
    have := exact_middle_pair_bound hp lo sum hg (by omega)
    omega
  by_cases special : N=3 ∧ y=0 ∧ h.count 4=0
  · have perm := exact_middle_three hp lo sum hg (by omega) special.2.2 (by omega)
    rw [T_perm perm,T_symmetric (by omega)]
  have noSym : N=3 → y=0 → h.count 4≠0 := by omega
  by_cases lim : x ≤ N+y+1
  · obtain ⟨w,lst,hw,hsmall,L,S,lift⟩ := prepare_slots (h.count 4) len ex pos small
    rcases screen_pay (s:=lst) (x:=x) (b:=h.count 4) (y:=y) check hn (by omega)
        (by omega) lim pair noSym res hw hsmall L (by omega) with
        key|⟨f,t,l,j,A,B,C,R,ap,coins,ha,hb,hc,cost⟩
    · apply covered (by omega) lo sum hg
      unfold keyOf
      rw [←hx,←hy,show h.length-h.count 4-2*x-2*y=N by omega]
      exact key
    · have base := make (lift _ _ _ _ coins)
      rw [show A=2*(x-l) by omega, show C=10*0+2*(C/2) by omega] at base
      refine finish_mixed (q:=0) (r:=C/2) (l:=l) (j:=j) (f:=f) (t:=t) (B:=B)
        (w:=w) hp lo base eq (by omega) hw hb (by omega) (low_completion later_low l j) ?_ ap
      unfold fourFee at cost
      split_ifs at cost ⊢ <;> omega
  · have n3 : 3≤N := by omega
    have dz : d=0 := by rw [ite_eq_right (by omega : ¬ N=2)] at res; omega
    obtain ⟨w,lst,hw,_,L,S,lift⟩ := prepare_slots 0 len ex pos small
    have ll : lst.length ≤ N+1 := by
      unfold payLimit at L
      split_ifs at L <;> omega
    let slots := Coins.flags lst
    have back : slots.map Prod.snd = lst := by simp [slots,Coins.flags,Function.comp_def]
    have le : slots.length=lst.length := by simp [slots,Coins.flags]
    rw [ite_eq_right (by omega : ¬ N=2)] at vol
    have st := strip_pack (s:=slots) (x:=x) (b:=h.count 4) (y:=y)
      (by rw [back]; omega) (by omega) (.inl (by omega))
    have co := Coins.fromStrip st
    rw [back] at co
    have plan := make (lift _ _ _ _ co)
    rw [show 0-w+h.count 4=h.count 4 by omega] at plan
    rw [dz, Nat.mul_zero, Nat.add_zero] at eq
    have done : MPlan ((h : Multiset ℕ)+Multiset.replicate x 2) := by
      rw [eq]
      unfold extrasD at plan ⊢
      simp only [Multiset.replicate_zero,add_zero,add_assoc] at plan ⊢
      exact plan
    exact le_trans (base_est done) (by omega)

theorem exact_middle {keys : List Key} (check : Screened keys)
    (covered : GroupsCovered keys) {h : List ℕ}
    (hp : 32 ≤ h.length) (lo : ∀ i ∈ h, 3 ≤ i)
    (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    T h ≤ (h.length-4)/2 := by
  by_contra! bad
  have few := exact_many_three (by omega) lo sum hg bad.le
  have pos := exact_middle_positive hp lo sum hg
  apply bad.not_ge
  by_cases one : h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) = 1
  · exact exact_middle_one hp lo sum hg one
  by_cases two : h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) = 2
  · obtain ⟨v,x,y,d,eq,hv,vol,res,ord,hx,hy⟩ := exact_middle_pair hp lo sum hg two
    refine from_slots (s:=[(true,v-1)]) (N:=2) check covered hp lo sum hg few eq ord hx hy
      (by decide) ?_ res ?_ ?_ ?_ ?_ (fun pay => pair_paid hv glue_law pay)
    · simp [units]; omega
    all_goals simp [show v-1≠0 by omega,extras]
  obtain ⟨v,r,s,x,y,d,N,pack,eq,vol,res,_,ord,hx,hy,len,ex,positive,small⟩ :=
    exact_middle_allocate hp lo sum hg (by omega)
  have n3 : 3≤N := by omega
  refine from_slots check covered hp lo sum hg few eq ord hx hy (by omega)
    ?_ ?_ len ex positive small (fun pay => pack.paid glue_law pay)
  · rw [ite_eq_right (by omega : ¬ N=2), Nat.add_zero]
    exact vol
  · rw [ite_eq_right (by omega : ¬ N=2), Nat.add_zero]
    exact res

end HalfBound
