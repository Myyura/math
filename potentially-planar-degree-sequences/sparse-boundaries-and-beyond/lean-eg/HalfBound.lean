import StreamUpper
import HalfBound.WordCost
import StreamLower
import PlanarDegreeSequences.Support
import HalfBound.Cap
import HalfBound.Certificate
import HalfBound.Combine

/-!
# Sparse recognition and the cost of adding vertices of degree two

Theorems 1.4 and 5.1 of the separate paper (5.1 and 5.5 in the
combined paper). The quantitative statements below have no hypothesis
about a construction, oracle, embedding, or unproved planar extension rule.

For Corollary 2.1 and Theorem 3.1 see SparseBoundary.StreamLower and
SparseBoundary.StreamUpper. All use the same Graph.Planar predicate.
-/
namespace HalfBound
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Extremal

/-- Closing the high-vertex construction is the only parameter of combine. -/
theorem build : Builder := combine allocate

/-- The number T of appended twos, defined as a natural infimum.
The domain on which a minimum exists is checked separately below. -/
noncomputable def T (h : List ℕ) : ℕ :=
  sInf {t : ℕ | Budget.Feasible h 0 t}

theorem minimum {h : List ℕ} (hp : 8 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum + 12 = 6*h.length) (hg : Graphic h) :
    Budget.IsMinimum h 0 (T h) := by
  have upper := Budget.maximal_core_upper hg core hp sum
  have avail : Set.Nonempty {t : ℕ | Budget.Feasible h 0 t} := ⟨_,upper⟩
  exact ⟨Nat.sInf_mem avail,fun _ ht => Nat.sInf_le (s:={t : ℕ | Budget.Feasible h 0 t}) ht⟩

/-- The no-leaf instance of the support formula computes the same T
used in the extremal and stability statements. Scores are signed. -/
theorem support_T (h : List ℕ) (even : h.sum % 2 = 0) (pos : ∃ x ∈ h, 0 < x) :
    ∃ C : Support.Multi.Candidate h 0,
      (∀ D : Support.Multi.Candidate h 0, D.graph.score ≤ C.graph.score) ∧
      (T h : ℤ) = ((h.sum/2 : ℕ) : ℤ) - C.graph.score ∧
      Budget.IsMinimum h 0 (T h) := by
  obtain ⟨C,best,minimal,cost,_⟩ := Support.Multi.support_minimum_formula h 0
    (Nat.zero_le _) even pos
  have avail : Set.Nonempty {t : ℕ | Budget.Feasible h 0 t} := ⟨_, minimal.1⟩
  have ge : C.graph.cost ≤ T h := minimal.2 _ (Nat.sInf_mem avail)
  have le : T h ≤ C.graph.cost :=
    Nat.sInf_le (s:={t : ℕ | Budget.Feasible h 0 t}) minimal.1
  rw [Nat.le_antisymm le ge]
  exact ⟨C,best,cost,minimal⟩

/-- Equivalent to the minimum in the paper, with the twos at the end. -/
theorem append_iff {h : List ℕ} (hp : 8 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum + 12 = 6*h.length) (hg : Graphic h) (t : ℕ) :
    Planaric (h ++ List.replicate t 2) ↔ T h ≤ t := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil h (show h ≠ [] by intro e; simp [e] at hp)
  have pos : ∃ x ∈ h, 0 < x := ⟨x,hx,by have := core x hx; omega⟩
  rw [← Budget.minimum_iff pos (minimum hp core sum hg) t]
  simpa only [Budget.Feasible,List.replicate_zero,List.append_nil] using
    (planaric_perm (List.perm_append_comm (l₁:=h) (l₂:=List.replicate t 2)))

/-- Uniform witness for a particular admissible degree list. -/
theorem constructive_upper {h : List ℕ} (hp : 8 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum + 12 = 6*h.length) (hg : Graphic h) :
    ∃ t, Planaric (h ++ List.replicate t 2) ∧ t ≤ h.length-6 ∧ 2*t ≤ h.length+30 := by
  have ht := minimum hp core sum hg
  exact ⟨T h, (append_iff hp core sum hg _).mpr le_rfl,
    ht.2 _ (Budget.maximal_core_upper hg core hp sum),
    (cost_consequence hp (build hp core sum hg) ht
      (ht.2 _ (Budget.maximal_core_upper hg core hp sum))).1⟩

/-- Theorem 1.4, including attainment and both upper bounds. -/
theorem extremal {p : ℕ} (hp : 8 ≤ p) :
    IsGreatest (budgets p) (M p) ∧ (p-4)/2 ≤ M p ∧ M p ≤ min (p-6) (p/2+15) :=
  maximum_bounds build hp

/-- Explicit two-sided error in the statement M(p) = p/2 + O(1). -/
theorem half_order {p : ℕ} (hp : 8 ≤ p) :
    p ≤ 2*M p + 5 ∧ 2*M p ≤ p + 30 := leading_term build hp

/-- Theorem 5.1. The gap and both operands use the shared minimum
predicate. The first conjunct rules out a truncated negative gap. -/
theorem stable {h : List ℕ} (hp : 8 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum + 12 = 6*h.length) (hg : Graphic h) :
    T h ≤ M h.length ∧
    h.length - h.count 3 ≤ 105 + 12*(M h.length - T h) := by
  have ht := minimum hp core sum hg
  exact ⟨(extremal hp).1.2 ⟨h,rfl,core,sum,hg,ht⟩, stability build hp core sum hg ht⟩

theorem bounded_gap {h : List ℕ} {k : ℕ} (hp : 8 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum + 12 = 6*h.length) (hg : Graphic h)
    (near : M h.length ≤ T h + k) :
    h.length - h.count 3 ≤ 105 + 12*k := by
  have := (stable hp core sum hg).2
  omega

/-- The asymptotic corollary for arbitrary families indexed by order.
Deficits are measured in units of one half, with the positive part. -/
theorem almost_all_three (h : ℕ → List ℕ)
    (ok : ∀ p, 8 ≤ p → (h p).length = p ∧ (∀ x ∈ h p, 3 ≤ x) ∧
      (h p).sum + 12 = 6*p ∧ Graphic (h p))
    (near : ∀ k : ℕ, ∃ N, ∀ p, N ≤ p → k * (p - 2*T (h p)) ≤ p) :
    ∀ k : ℕ, ∃ N, ∀ p, N ≤ p → k * (p - (h p).count 3) ≤ p := by
  apply sublinear build h (fun p => T (h p)) _ near
  intro p hp
  obtain ⟨l,c,s,g⟩ := ok p hp
  exact ⟨l,c,s,g,minimum (by omega) c (by omega) g⟩

end HalfBound
