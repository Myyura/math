import HalfBound.Delay
import BoundaryCorollaries
/-! Split a graphic list at the triangulation sum into high and low
entries. When the high sum is odd, the two omitted incidences are saved
at a high vertex and a low one, to be restored by a bridge. Reserving a
five whenever possible keeps all threes available for the edge slots. -/
namespace HalfBound
open SparseBoundary

structure Split (h : List ℕ) where
  high : List ℕ
  a : ℕ
  c : ℕ
  par : ℕ
  bit : par ≤ 1
  alen : a ≤ h.count 3
  clen : c ≤ h.count 5
  prefer : 0 < h.count 5 → a = h.count 3
  save : a+c+par = h.count 3 + h.count 5
  even : (a+c)%2=0
  len : high.length + h.count 3 + h.count 4 + h.count 5 = h.length
  bounds : ∀ x ∈ high, 6 ≤ x ∧ x < h.length
  sum : high.sum + 12 + par = 6*high.length + 3*h.count 3 + 2*h.count 4 + h.count 5
  hs : high.sum%2=0
  sorted : high.Pairwise (· ≥ ·)
  repr : (h : Multiset ℕ) = (high : Multiset ℕ) + extrasD a (h.count 4) c 0 ∧ par=0 ∨
    ∃ v r l, high.Perm (v::r) ∧
      (h : Multiset ℕ) = (v+1)::ₘ(l+1)::ₘ((r : Multiset ℕ) + extrasD a (h.count 4) c 0) ∧
      (l=2 ∨ l=4) ∧ par=1

private def highs (h : List ℕ) := h.filter (fun x => decide (6 ≤ x))

private theorem cast_cons (x : ℕ) (d : List ℕ) :
    ((x::d : List ℕ) : Multiset ℕ) = x ::ₘ (d : Multiset ℕ) := rfl

private theorem decompose (h : List ℕ) (core : ∀ x ∈ h, 3 ≤ x) :
    (h : Multiset ℕ) = (highs h : Multiset ℕ) + extrasD (h.count 3) (h.count 4) (h.count 5) 0 := by
  induction h with
  | nil => simp [highs,extrasD]
  | cons x h ih =>
    have low := core x (by simp)
    have aux := ih (fun _ hx => core _ (List.mem_cons_of_mem _ hx))
    change x ::ₘ (h : Multiset ℕ) = _
    rw [aux]
    rcases show x=3 ∨ x=4 ∨ x=5 ∨ 6≤x by omega with rfl|rfl|rfl|hi
    · simp [highs,extrasD,Multiset.replicate_succ,Multiset.cons_add,Multiset.add_cons]
    · simp [highs,extrasD,Multiset.replicate_succ,Multiset.cons_add,Multiset.add_cons]
    · simp [highs,extrasD,Multiset.replicate_succ,Multiset.add_cons]
    · simp [highs,hi,show x≠3 by omega,show x≠4 by omega,show x≠5 by omega,
        cast_cons,Multiset.cons_add,-Multiset.cons_coe]

private theorem decompose_stats (h : List ℕ) (core : ∀ x ∈ h, 3 ≤ x)
    (sum : h.sum + 12 = 6*h.length) :
    (highs h).length + h.count 3 + h.count 4 + h.count 5 = h.length ∧
    (highs h).sum + 12 = 6*(highs h).length + 3*h.count 3 + 2*h.count 4 + h.count 5 := by
  have size := congrArg Multiset.card (decompose h core)
  have total := congrArg Multiset.sum (decompose h core)
  simp [extrasD,Multiset.sum_add,Multiset.sum_replicate] at size total
  omega

private theorem keep_one_low (a b c : ℕ) (odd : (a+c)%2=1) :
    ∃ x y l, x ≤ a ∧ y ≤ c ∧ (0 < c → x = a) ∧ x+y+1=a+c ∧ (l=2 ∨ l=4) ∧
      extrasD a b c 0 = (l+1) ::ₘ extrasD x b y 0 := by
  cases c with
  | succ c =>
    refine ⟨a,c,4,le_rfl,by omega,fun _ => rfl,by omega,Or.inr rfl,?_⟩
    simp [extrasD, Multiset.replicate_succ,Multiset.add_cons]
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      refine ⟨a,0,2,by omega,le_rfl,by omega,by omega,Or.inl rfl,?_⟩
      simp [extrasD, Multiset.replicate_succ,Multiset.cons_add]

private theorem split_off_high (s : List ℕ) (hi : ∀ x ∈ s, 6 ≤ x) (odd : s.sum % 2 = 1) :
    ∃ v r, 6 ≤ v ∧ s.Perm ((v+1)::r) := by
  have big : ∃ x ∈ s, 7 ≤ x := by
    by_contra! small
    have all : ∀ x ∈ s, x=6 := fun x hx => by have := hi x hx; have := small x hx; omega
    have e : s = List.replicate s.length 6 := by
      apply List.ext_getElem
      · simp
      · intro i l r
        rw [List.getElem_replicate,all _ (List.getElem_mem _)]
    have es := congrArg List.sum e
    simp at es
    omega
  obtain ⟨x,hx,h7⟩ := big
  exact ⟨x-1,s.erase x,by omega,by rw [Nat.sub_add_cancel (by omega)];exact List.perm_cons_erase hx⟩

private theorem reorder (d : List ℕ) :
    ∃ s : List ℕ, s.Perm d ∧ s.Pairwise (· ≥ ·) := by
  let le := fun a b : ℕ => decide (a ≥ b)
  refine ⟨d.mergeSort le,List.mergeSort_perm ..,?_⟩
  simpa [le] using List.pairwise_mergeSort (le:=le) (by simp [le]; omega)
      (by simp [le]; omega) d

/-- Sort the adjusted highs *after* reserving the endpoint. In particular
no uniqueness or order-preservation assumption on the largest degree is
needed: the certificate records the endpoint up to a permutation. -/
theorem split_list {h : List ℕ} (_hp : 8 ≤ h.length) (core : ∀ x ∈ h, 3 ≤ x)
    (sum : h.sum + 12 = 6*h.length) (graphic : Graphic h) : Nonempty (Split h) := by
  obtain ⟨len,vol⟩ := decompose_stats h core sum
  have eq := decompose h core
  have bound : ∀ x ∈ highs h, 6 ≤ x ∧ x < h.length := by
    intro x hx
    obtain ⟨mem,hi⟩ := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true hi,graphic_degree_lt graphic x mem⟩
  by_cases even : (highs h).sum % 2 = 0
  · obtain ⟨s,perm,sorted⟩ := reorder (highs h)
    have l := perm.length_eq
    have t := perm.sum_nat
    refine ⟨⟨s,h.count 3,h.count 5,0,by decide,le_rfl,le_rfl,fun _ => rfl,rfl,by omega,by omega,
      fun x hx => bound x (perm.mem_iff.mp hx),by omega,by omega,sorted,Or.inl ⟨?_,rfl⟩⟩⟩
    rw [Multiset.coe_eq_coe.mpr perm]
    exact eq
  obtain ⟨a,c,w,ab,cb,prefer,save,wl,loweq⟩ :=
    keep_one_low (h.count 3) (h.count 4) (h.count 5) (by omega)
  obtain ⟨v,r,v6,ph⟩ :=
    split_off_high (highs h) (fun x hx => (bound x hx).1) (by omega)
  obtain ⟨s,perm,sorted⟩ := reorder (v::r)
  have hl := ph.length_eq
  have ht := ph.sum_nat
  have sl := perm.length_eq
  have st := perm.sum_nat
  simp only [List.length_cons,List.sum_cons] at hl ht sl st
  refine ⟨⟨s,a,c,1,by decide,ab,cb,prefer,save,by omega,by omega,?_,by omega,by omega,
    sorted,Or.inr ⟨v,r,w,perm,?_,wl,rfl⟩⟩⟩
  · intro x hx
    rcases List.mem_cons.mp (perm.mem_iff.mp hx) with rfl | hr
    · have := bound (x+1) (ph.mem_iff.mpr (by simp))
      omega
    · exact bound x (ph.mem_iff.mpr (List.mem_cons_of_mem _ hr))
  · rw [eq,Multiset.coe_eq_coe.mpr ph,loweq]
    rw [cast_cons,Multiset.cons_add, Multiset.add_cons]

end HalfBound

