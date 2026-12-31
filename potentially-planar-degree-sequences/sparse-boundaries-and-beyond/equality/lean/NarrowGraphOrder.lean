import NarrowGraphSplit
namespace HalfBound.Strict
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Spectrum ExactAlloc
set_option maxHeartbeats 800000

theorem ordered4 {h : List ℕ} (low : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length)
    (hg : Graphic h) (hp : 10 ≤ h.length) :
    ∃ s : List ℕ, s.Pairwise (· ≥ ·) ∧ (∀ x ∈ s, 4 ≤ x ∧ x < h.length) ∧
      s.length + h.count 3 = h.length ∧
      s.sum + 12 = 3*h.length+3*s.length ∧
      (h : Multiset ℕ) = (s : Multiset ℕ) + Multiset.replicate (h.count 3) 3 := by
  obtain ⟨size,vol⟩ := decompose_stats h low sum
  obtain ⟨s,perm,sorted⟩ := reorder
    (highs h ++ List.replicate (h.count 4) 4 ++ List.replicate (h.count 5) 5)
  have rl := perm.length_eq
  have rs := perm.sum_nat
  simp [List.sum_append] at rl rs
  refine ⟨s,sorted,?_,by omega,by omega,?_⟩
  · intro u hu
    have hm := perm.mem_iff.mp hu
    simp only [List.mem_append,List.mem_replicate] at hm
    rcases hm with (mem|⟨_,rfl⟩)|⟨_,rfl⟩
    · obtain ⟨m,e⟩ := List.mem_filter.mp mem
      exact ⟨by have := of_decide_eq_true e; omega,graphic_degree_lt hg u m⟩
    all_goals omega
  rw [decompose h low,Multiset.coe_eq_coe.mpr perm]
  simp only [←Multiset.coe_add,Multiset.coe_replicate,extrasD,Multiset.replicate_zero,add_zero]
  ac_rfl

theorem use_done {h : List ℕ} {s : List ℕ} {r α : ℕ}
    (d : Done (s : Multiset ℕ) r α)
    (decomp : (h : Multiset ℕ) = (s : Multiset ℕ) + Multiset.replicate (h.count 3) 3)
    (threes : h.count 3 = (2+α)+2*r)
    (cost : r=(h.length-6)/2) : T h ≤ (h.length-6)/2 := by
  obtain ⟨l,p,sp⟩ := d
  have eq : (↑(List.replicate r 2 ++ h : List ℕ) : Multiset ℕ) =
      ((s : Multiset ℕ) + Multiset.replicate (2+α) 3) + extrasD (2*r) 0 0 r := by
    rw [← Multiset.coe_add,Multiset.coe_replicate,decomp,threes,Multiset.replicate_add]
    simp only [extrasD,Multiset.replicate_zero,add_zero]
    ac_rfl
  have pl : Planaric (List.replicate r 2 ++ h) := by
    rcases p with f | g
    · exact f.realize mixed_patches sp _ eq
    · exact g.realize sp _ eq
  unfold T
  rw [←cost]
  apply Nat.sInf_le (s:={q : ℕ | Budget.Feasible h 0 q})
  change Budget.Feasible h 0 r
  simpa [Budget.Feasible] using pl

end HalfBound.Strict
