import HalfBound.ExactAllocChoice
import PlanarDegreeSequences.Spectrum

/-!
# Classification at the sharp threshold

With at most five vertices left after removing pairs of threes, the
surviving core is a triangle, a tetrahedron, or a triangular bipyramid.
The two exceptional lists are given explicitly as permutations.
-/
namespace HalfBound
open Multiset SparseBoundary ExactAlloc
set_option maxHeartbeats 3000000

private theorem ordered_core {h : List ℕ} (hp : 223 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length)
    (hg : Graphic h) (narrow : h.length ≤ 2*(h.count 3/2)+5) :
    ∃ (r : List ℕ) (x b y α : ℕ),
      b = h.count 4 ∧ 106 ≤ x ∧ α ≤ 1 ∧ 3 ≤ r.length ∧
      r.length + α + b + 2*y ≤ 5 ∧
      h.length = r.length + α + b + 2*y + 2*x ∧
      (∀ v ∈ r, 5 ≤ v ∧ v < h.length) ∧ r.Pairwise (· ≥ ·) ∧
      r.sum + 12 = 6*r.length + 6*x + 3*α + 2*b + 2*y ∧
      (h : Multiset ℕ) = (r : Multiset ℕ) + extrasD (2*x+α) b (2*y) 0 := by
  have bound : ∀ u ∈ highs h, 6 ≤ u ∧ u < h.length := by
    intro u hu
    obtain ⟨mem,hi⟩ := List.mem_filter.mp hu
    exact ⟨of_decide_eq_true hi,graphic_degree_lt hg u mem⟩
  obtain ⟨len,vol⟩ := decompose_stats h core sum
  have large := three_high hp (by omega) bound len vol
  obtain ⟨r,perm,sorted⟩ := reorder (highs h ++ List.replicate (h.count 5%2) 5)
  have rl := perm.length_eq
  have rs := perm.sum_nat
  simp [List.sum_append] at rl rs
  refine ⟨r,h.count 3/2,h.count 4,h.count 5/2,h.count 3%2,rfl,by omega,by omega,
    by omega,by omega,by omega,?_,sorted,by omega,?_⟩
  · intro v hv
    rcases List.mem_append.mp (perm.mem_iff.mp hv) with h₁|h₂
    · have := bound v h₁
      omega
    · have := (List.mem_replicate.mp h₂).2
      omega
  · rw [decompose h core,Multiset.coe_eq_coe.mpr perm,←Multiset.coe_add,
        Multiset.coe_replicate,show 2*(h.count 3/2)+h.count 3%2=h.count 3 by omega]
    have fives : Multiset.replicate (h.count 5) 5 =
        Multiset.replicate (h.count 5%2) 5 + Multiset.replicate (2*(h.count 5/2)) 5 := by
      rw [←Multiset.replicate_add,Nat.mod_add_div]
    unfold extrasD
    rw [fives]
    ac_rfl

theorem exact_small_allocate_general {h : List ℕ} (hp : 235 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length)
    (hg : Graphic h) (narrow : h.length ≤ 2*(h.count 3/2)+5) :
    h.Perm (PlanarDegreeSequences.Spectrum.symmetric h.length) ∨
    (h.length%2=1 ∧ h.Perm (PlanarDegreeSequences.Spectrum.core 1 ((h.length-4)/2))) ∨
    ∃ (t : Multiset ℕ) (s : Slots) (x y : ℕ),
      (FlexPack t s ∨ SevenPack t s) ∧ s.length ≤ 9 ∧ units s=3*x+h.count 4+y ∧
      (h : Multiset ℕ)=t+extrasD (2*x) (h.count 4) (2*y) 0 ∧
      105 ≤ x ∧ y ≤ 1 ∧ x < (h.length-4)/2 := by
  obtain ⟨r,x,b,y,α,be,hx,hα,len,h5,ord,lo,sort,vol,eq⟩ :=
    ordered_core (by omega) core sum hg narrow
  rcases centre_choice (by omega) hx hα len h5 ord lo sort vol with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨⟨s,pack,sl,weight⟩,lt⟩
  · left
    apply Multiset.coe_eq_coe.mp
    simp only [List.length_cons,List.length_nil] at ord
    rw [eq,show 2*x+α=h.length-3 by omega]
    simp [PlanarDegreeSequences.Spectrum.symmetric,extrasD,-Multiset.cons_coe,Multiset.coe_replicate, Multiset.cons_add]
  · right; left
    simp only [List.length_cons,List.length_nil] at ord
    refine ⟨by omega,Multiset.coe_eq_coe.mp ?_⟩
    rw [eq,PlanarDegreeSequences.Spectrum.core,show (h.length-4)/2=x by omega,
      show 1+2*x+3=h.length-1 by omega,show 2*x+3=h.length-2 by omega]
    simp [extrasD,-Multiset.cons_coe,Multiset.coe_replicate,Multiset.cons_add]
    rw [add_comm]
    change 3 ::ₘ _ ::ₘ _ ::ₘ _ ::ₘ ((4::ₘ0) + _) = _
    simp only [Multiset.cons_add, zero_add, Multiset.cons_swap]
  · right; right
    refine ⟨_,s,x-1,y,pack,sl,by omega,?_,by omega,by omega,lt⟩
    rw [eq,be]
    unfold extrasD
    have cubic : Multiset.replicate (2*x+α) 3 =
        Multiset.replicate (2+α) 3 + Multiset.replicate (2*(x-1)) 3 := by
      rw [←Multiset.replicate_add,show 2+α+2*(x-1)=2*x+α by omega]
    rw [cubic]
    ac_rfl

theorem exact_small_allocate {h : List ℕ} (hp : 318 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length)
    (hg : Graphic h) (narrow : h.length ≤ 2*(h.count 3/2)+5) :
    h.Perm (PlanarDegreeSequences.Spectrum.symmetric h.length) ∨
    (h.length%2=1 ∧ h.Perm (PlanarDegreeSequences.Spectrum.core 1 ((h.length-4)/2))) ∨
    ∃ (t : Multiset ℕ) (s : Slots) (x y : ℕ),
      (FlexPack t s ∨ SevenPack t s) ∧ s.length ≤ 9 ∧ units s=3*x+h.count 4+y ∧
      (h : Multiset ℕ)=t+extrasD (2*x) (h.count 4) (2*y) 0 ∧
      105 ≤ x ∧ y ≤ 1 ∧ x < (h.length-4)/2 := by
  exact exact_small_allocate_general (by omega) core sum hg narrow

end HalfBound

