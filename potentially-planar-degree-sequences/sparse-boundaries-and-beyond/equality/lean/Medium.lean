import HalfBound.ExactCompletion
namespace HalfBound.Strict
open SparseBoundary Multiset ExactAlloc Middle
open private middle_core from HalfBound.ExactMiddle
set_option maxHeartbeats 2000000
theorem strict_allocate {h : List ℕ} (_hp : 16 ≤ h.length)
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

theorem strict_pair {h : List ℕ} (_hp : 16 ≤ h.length)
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

theorem strict_positive {h : List ℕ} (hp : 16 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    1 ≤ h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) := by
  obtain ⟨t,x,y,_,n,vol,hx,hy,_,_⟩ := middle_core core sum hg
  by_contra! bad
  have z : t=0 := Multiset.card_eq_zero.mp (by omega)
  rw [z,Multiset.sum_zero,Multiset.card_zero] at vol
  omega

theorem strict_pair_bound {h : List ℕ} (hp : 16 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (two : h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) = 2) :
    h.count 3/2 ≤ h.count 5/2+1 := by
  obtain ⟨v,x,y,d,eq,_,vol,_,size,hx,hy⟩ := strict_pair hp core sum hg two
  have inH : v+2*d ∈ h := by
    apply Multiset.mem_coe.mp
    rw [eq]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_self _ _))
  have := graphic_degree_lt hg _ inH
  omega

end HalfBound.Strict
