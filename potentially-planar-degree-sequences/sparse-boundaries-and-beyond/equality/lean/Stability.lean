import Reduction

namespace HalfBound.Strict
open SparseBoundary
set_option maxHeartbeats 3000000

/-- Bound the entire order unless the cubic pairs already pay for the minimum. -/
theorem bounds {h : List ℕ} {δ : ℕ} (hp : 4 ≤ h.length) (lo : ∀ i ∈ h, 3 ≤ i)
    (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (near : h.length ≤ 2*T h + 5 + 2*δ) :
    T h ≤ h.count 3/2 ∨ h.length ≤ 69+12*δ := by
  by_cases large : 18 < T h
  swap
  · omega
  by_cases size : 16 ≤ h.length
  swap
  · omega
  rcases reduce size lo sum hg with small|prepared
  · omega
  obtain ⟨N,x,y,w,d,s,order,hx,hy,hn,pair,hd,hw,sw,len,vol,run⟩ := prepared
  by_cases over : x < T h
  swap
  · omega
  right
  let V := s.sum
  let m := payLimit N w d
  obtain ⟨hm,mn,six,ltd⟩ := edge_limits hn (m:=m) rfl
  by_cases full : m ≤ x
  · let f := if 3≤d then d-1 else 0
    let t := min (2*d) 4
    have ap : ExtPay d f t := .inl (by unfold ApexPay f t; split <;> omega)
    have fy : f≤y := by unfold f; split_ifs at hd ⊢ <;> omega
    have fit : 2*x+w+m ≤ V+1 := by unfold V; split_ifs at hd vol <;> omega
    let l := min (y-f) ((V+1-2*x-w-m)/2)
    have le : l ≤ y-f := min_le_left _ _
    have coins := mixed (s:=s) (m:=m) (V:=V) (x:=x) (w:=w) (r:=l)
      len rfl (by omega) full (by unfold l; omega)
    have cost : T h + (y-f-l)/6 ≤ t+(V-2*x-w-l)+(if (y-f-l)%6=0 then 0 else 1) := by
      by_contra! bad
      have bound := run (T h-1) (by omega)
        ⟨f,t,y-f-l,w,_,_,ap,coins,le_rfl,by omega,by rw [ite_eq_right (Nat.lt_irrefl w),Nat.add_zero]; omega⟩
      omega
    have ub := full_cost (b:=h.count 4) (δ:=δ) hn hd vol (m:=m) rfl (f:=f) rfl
      (t:=t) rfl (by omega) over fit (l:=l) rfl cost
    omega
  · let f := if 6*d≤y then 6*d else if 3≤d then d-1 else 0
    let t := if 6*d≤y then 0 else min (2*d) 4
    have ap : ExtPay d f t := by
      by_cases pay : 6*d≤y
      · exact .inr ⟨d,le_rfl,by simp [f,pay],by simp [t,pay]⟩
      · left
        simp only [ApexPay, f, t, ite_eq_right pay]
        split <;> omega
    have fy : f ≤ y := by unfold f; split_ifs at hd ⊢ <;> omega
    have fee : t≤4 ∧ t≤d+2 ∧ 12*t+2*f ≤ 12*d+24 ∧
        (d=0 → f=0 ∧ t=0) ∧ (12*t+2*f ≤ 12*d ∨ y≤23) := by
      clear * - f t
      unfold f t
      split_ifs <;> omega
    have room : 2*x ≤ V := by unfold V; split_ifs at vol hd <;> omega
    have lower : ∀ {B u}, Coins s (2*x) B 0 u → B≤w →
        T h+(y-f)/6 ≤ t+1+(if B<w then 1 else 0)+u := by
      intro B u coins bw
      by_contra! bad
      have bound := run (T h-1) (by omega)
        ⟨f,t,y-f,B,0,u,ap,coins,bw,by omega,by split_ifs at bad ⊢ <;> omega⟩
      omega
    rw [order]
    refine partial_cost hn hw vol (m:=m) rfl fee (by omega) large (by omega) room ?_ ?_
    · obtain ⟨u,coins,cost⟩ := pay_two len rfl room
      exact le_trans (lower coins (by omega)) (Nat.add_le_add_left cost _)
    · intro ok
      obtain ⟨B,u,coins,bw,left,cost⟩ := pay_three len rfl room ok w
      have indicator : (if B<w then 1 else 0) ≤ (if V<w+2*x+m then 1 else 0) := by
        split_ifs <;> omega
      exact le_trans (lower coins bw) (Nat.add_le_add (Nat.add_le_add_left indicator _) cost)

theorem stability {h : List ℕ} {δ : ℕ} (hp : 4 ≤ h.length) (lo : ∀ i ∈ h, 3 ≤ i)
    (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (near : h.length ≤ 2*T h + 5 + 2*δ) :
    h.length - 2*(h.count 3/2) ≤ 69+12*δ := by
  have := bounds hp lo sum hg near
  omega

/-- Integer slack D also covers arbitrary real tolerances by taking
D to be the floor of twice the tolerance. Only odd D can cost five more. -/
theorem bounds_slack {h : List ℕ} {D : ℕ} (hp : 4 ≤ h.length) (lo : ∀ i ∈ h, 3 ≤ i)
    (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (near : h.length ≤ 2*T h + 5 + D) :
    T h ≤ h.count 3/2 ∨ h.length ≤ 74+6*D := by
  by_cases down : h.length ≤ 2*T h + 5 + 2*(D/2)
  · have := bounds hp lo sum hg down
    omega
  · have := bounds (δ:=(D+1)/2) hp lo sum hg (by omega)
    omega

#print axioms bounds_slack
#print axioms bounds
#print axioms stability
end HalfBound.Strict
