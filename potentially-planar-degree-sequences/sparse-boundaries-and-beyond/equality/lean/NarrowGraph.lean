import NarrowGraphOrder
import NarrowGraphPack

/-!
A strict realization for every order at least ten in the narrow case,
apart from the symmetric and odd-order witnesses. The degree sum and
the degree cap alone force all the base-graph inequalities.
-/
namespace HalfBound.Strict
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Spectrum
set_option maxHeartbeats 1400000

theorem narrow_graph {h : List ℕ} (hp : 10 ≤ h.length)
    (low : ∀ i ∈ h, 3 ≤ i) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (narrow : h.length ≤ 2*(h.count 3/2)+5) :
    h.Perm (symmetric h.length) ∨ (h.length%2=1 ∧ h.Perm (oddSecond h.length)) ∨
      T h ≤ (h.length-6)/2 := by
  obtain ⟨s,sort,bounds,ord,vol,eq⟩ := ordered4 low sum hg hp
  have hr : 2 ≤ (h.length-6)/2 := by omega
  have length : s.length ≤ 5 := by omega
  match s with
  | [] | [_] | [_,_] =>
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at vol bounds
    all_goals omega
  | [a,b,c] =>
    obtain ⟨_,ha⟩ := bounds a (by simp)
    obtain ⟨_,hb⟩ := bounds b (by simp)
    obtain ⟨_,hc⟩ := bounds c (by simp)
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at vol ord
    left
    apply Multiset.coe_eq_coe.mp
    rw [eq,show h.count 3=h.length-3 by omega,show a=h.length-1 by omega,
       show b=h.length-1 by omega,show c=h.length-1 by omega]
    simp [symmetric,-Multiset.cons_coe,Multiset.coe_replicate,Multiset.cons_add]
  | [a,b,c,d] =>
    obtain ⟨a4,ha⟩ := bounds a (by simp)
    obtain ⟨b4,hb⟩ := bounds b (by simp)
    obtain ⟨c4,hc⟩ := bounds c (by simp)
    obtain ⟨d4,hd⟩ := bounds d (by simp)
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at vol ord
    simp [List.pairwise_cons] at sort
    right
    by_cases even : h.length%2=0
    · right
      apply use_done (r:=(h.length-6)/2) (α:=0) _ eq (by omega) rfl
      exact tetra hr (by omega) (by omega) (by omega) c4 d4 (by omega)
    by_cases end4 : d=4
    · left
      refine ⟨by omega,Multiset.coe_eq_coe.mp ?_⟩
      rw [eq,show h.count 3=h.length-4 by omega,show a=h.length-1 by omega,
         show b=h.length-1 by omega,show c=h.length-2 by omega,end4]
      simp [oddSecond,-Multiset.cons_coe,Multiset.coe_replicate,Multiset.cons_add]
    · right
      apply use_done (r:=(h.length-6)/2) (α:=1) _ eq (by omega) rfl
      exact seven hr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | [a,b,c,d,e] =>
    obtain ⟨a4,ha⟩ := bounds a (by simp)
    obtain ⟨b4,hb⟩ := bounds b (by simp)
    obtain ⟨c4,hc⟩ := bounds c (by simp)
    obtain ⟨d4,hd⟩ := bounds d (by simp)
    obtain ⟨e4,he⟩ := bounds e (by simp)
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at vol ord
    simp [List.pairwise_cons] at sort
    right; right
    apply use_done (r:=(h.length-6)/2) (α:=0) _ eq (by omega) rfl
    exact bipyramid hr (by omega) (by omega) (by omega) c4 d4 e4 (by omega)
  | _::_::_::_::_::_::_ => simp at length; omega

#print axioms narrow_graph
end HalfBound.Strict
