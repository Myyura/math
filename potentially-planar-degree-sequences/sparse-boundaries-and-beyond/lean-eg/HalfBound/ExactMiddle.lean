import HalfBound.ExactMiddleSweep

/-! The complete parity-adjusted allocation, including the two-vertex case. -/
namespace HalfBound
open SparseBoundary Multiset ExactAlloc Middle
set_option maxHeartbeats 2000000

private theorem middle_core {h : List ℕ} (core : ∀ x ∈ h, 3 ≤ x)
    (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    ∃ (t : Multiset ℕ) (x y : ℕ),
      (h : Multiset ℕ) = t + extrasD (2*x) (h.count 4) (2*y) 0 ∧
      t.card + 2*x + h.count 4 + 2*y = h.length ∧
      t.sum+12 = 6*t.card + 2*(3*x+h.count 4+y) ∧
      x=h.count 3/2 ∧ y=h.count 5/2 ∧
      (∀ v ∈ t, 3 ≤ v ∧ v < h.length) ∧ (3 ≤ t.card → Success h.length t) := by
  have bound : ∀ u ∈ highs h, 6 ≤ u ∧ u < h.length := by
    intro u hu
    obtain ⟨mem,hi⟩ := List.mem_filter.mp hu
    exact ⟨of_decide_eq_true hi,graphic_degree_lt hg u mem⟩
  obtain ⟨len,vol⟩ := decompose_stats h core sum
  obtain ⟨d,perm,sort⟩ := reorder (highs h)
  let x := h.count 3/2
  let y := h.count 5/2
  let t : Multiset ℕ := (highs h : Multiset ℕ)+
    Multiset.replicate (h.count 3%2) 3 + Multiset.replicate (h.count 5%2) 5
  have nc : t.card = (highs h).length + h.count 3%2 + h.count 5%2 := by simp [t]
  have ns : t.sum+12 = 6*t.card + 2*(3*x+h.count 4+y) := by
    rw [nc]
    simp [t,x,y,Multiset.sum_add,Multiset.sum_replicate]
    omega
  have decomp : (h : Multiset ℕ) = t + extrasD (2*x) (h.count 4) (2*y) 0 := by
    rw [decompose h core,split_odd]
    unfold x y t
    ac_rfl
  have high : ∀ v ∈ t, 3 ≤ v ∧ v < h.length := by
    intro v hv
    have hm : v ∈ (h : Multiset ℕ) := by rw [decomp]; exact Multiset.mem_add.mpr (.inl hv)
    exact ⟨core v (Multiset.mem_coe.mp hm),graphic_degree_lt hg v (Multiset.mem_coe.mp hm)⟩
  refine ⟨t,x,y,decomp,by unfold x y; omega,ns,rfl,rfl,high,?_⟩
  have even : t.sum%2=0 := by omega
  intro size
  by_cases short : t.card ≤ 4
  · have hsmall : 3 ≤ t.toList.length ∧ t.toList.length ≤ 4 := by simpa using And.intro size short
    have hev : t.toList.sum%2=0 := by simpa using even
    have good := Middle.few t.toList hsmall (fun v hv => high v (by simpa using hv)) hev
    simpa using good
  unfold t at even ⊢
  rw [← Multiset.coe_eq_coe.mpr perm] at even ⊢
  exact Middle.initial sort (fun u hu => bound u (perm.mem_iff.mp hu))
    (by rw [perm.length_eq]; omega) (by omega) (by omega) even

theorem exact_middle_allocate {h : List ℕ} (_hp : 32 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (big : 3 ≤ h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2)) :
    ∃ (v : ℕ) (r : Multiset ℕ) (s : Slots) (x y d N : ℕ),
      Pack (v::ₘr) s ∧
      (h : Multiset ℕ) = ((v+2*d)::ₘr) + extrasD (2*x) (h.count 4) (2*y) 0 ∧
      units s + d = 3*x+h.count 4+y ∧ d ≤ y-x ∧ N = r.card+1 ∧
      h.length=N+2*x+h.count 4+2*y ∧ x=h.count 3/2 ∧ y=h.count 5/2 ∧
      (s.filter (fun e => e.2 != 0)).length ≤ N+1 ∧
      extras (s.filter (fun e => e.2 != 0)) ≤ 6 ∧
      (d>0 → (s.filter (fun e => e.2 != 0)).length ≤ N-1 ∧
        extras (s.filter (fun e => e.2 != 0)) ≤ 3) ∧
      (N≤4 → (s.filter (fun e => e.2 != 0)).length ≤ N) := by
  obtain ⟨t,x,y,eq,n,vol,hx,hy,_,make⟩ := middle_core core sum hg
  obtain ⟨v,D,r,s,base,cap,par,pack,sz,mk,pos,short⟩ := make (by omega)
  have pay := pack.balance
  have c : t.card=r.card+1 := by rw [base,Multiset.card_cons]
  rw [base,Multiset.sum_cons,Multiset.card_cons] at vol
  rw [Multiset.sum_cons,Multiset.card_cons] at pay
  refine ⟨v,r,s,x,y,D/2,t.card,pack,?_,by omega,?_,c,by omega,hx,hy,sz,mk,?_,short⟩
  · rw [eq,base,show 2*(D/2)=D by omega]
  · by_cases hp : D>0
    · have := (pos hp).1
      omega
    · omega
  · intro hd
    obtain ⟨_,l,u⟩ := pos (by omega)
    rw [c,Nat.add_sub_cancel]
    exact ⟨l,u⟩

theorem exact_middle_pair {h : List ℕ} (_hp : 32 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (two : h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) = 2) :
    ∃ (v x y d : ℕ),
      (h : Multiset ℕ)=((v+2*d)::ₘv::ₘ0)+extrasD (2*x) (h.count 4) (2*y) 0 ∧
      3≤v ∧ (v-1)+d+1=3*x+h.count 4+y ∧ d≤y+1-x ∧
      h.length=2+2*x+h.count 4+2*y ∧ x=h.count 3/2 ∧ y=h.count 5/2 := by
  obtain ⟨t,x,y,eq,n,vol,hx,hy,lo,_⟩ := middle_core core sum hg
  obtain ⟨d,perm,sort⟩ := reorder t.toList
  have card : t.card=2 := by omega
  have len : d.length=2 := by rw [perm.length_eq, Multiset.length_toList,card]
  have base : (d : Multiset ℕ) = t := by rw [Multiset.coe_eq_coe.mpr perm,Multiset.coe_toList]
  match d with
  | [a,v] =>
    rw [card,←base,Multiset.sum_coe] at vol
    simp only [List.sum_cons,List.sum_nil] at vol
    rw [←base] at eq lo
    simp [List.pairwise_cons] at sort lo
    refine ⟨v,x,y,(a-v)/2,?_,by omega,by omega,by omega,by omega,hx,hy⟩
    rw [eq,show v+2*((a-v)/2)=a by omega]
    rfl
  | [] | [_] | _::_::_::_ => simp at len

end HalfBound

