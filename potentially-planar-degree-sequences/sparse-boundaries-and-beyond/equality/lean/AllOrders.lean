import LowOrders
import Final

/-! # Exact worst cost, spectrum and equality cases at every order -/
namespace HalfBound.Strict
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Spectrum
open PlanarDegreeSequences.Extremal
set_option maxHeartbeats 800000

theorem threshold_upper_all {h : List ℕ} (hp : 4 ≤ h.length)
    (lo : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    T h ≤ allBound h.length := by
  by_cases large : 8 ≤ h.length
  · unfold allBound; rw [ite_eq_right (by omega)]
    exact threshold_upper large lo sum hg
  · exact (small_orders hp (by omega) lo sum hg).2.1

theorem maximum_all {p : ℕ} (hp : 4 ≤ p) :
    IsGreatest (budgets p) (allBound p) ∧ M p = allBound p ∧ T (symmetric p) = M p := by
  apply greatest_of_upper hp
  rintro h rfl lo sum hg
  exact threshold_upper_all hp lo sum hg

/-- The second general family occurs precisely at odd orders at least
nine. Orders six and nine each have one further list. -/
theorem classification_all {h : List ℕ} (hp : 4 ≤ h.length)
    (lo : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    T h = M h.length ↔
      h.Perm (symmetric h.length) ∨
      (9 ≤ h.length ∧ h.length%2=1 ∧ h.Perm (oddSecond h.length)) ∨
      (h.length=6 ∧ h.Perm [5,4,4,4,4,3]) ∨
      (h.length=9 ∧ h.Perm [6,6,6,6,6,3,3,3,3]) := by
  by_cases large : 8 ≤ h.length
  · rw [classification large lo sum hg]
    simp only [show h.length ≠ 6 by omega,false_and,false_or]
    apply or_congr_right
    apply or_congr_left
    exact ⟨fun ⟨odd,e⟩ => ⟨by omega,odd,e⟩,fun ⟨_,odd,e⟩ => ⟨odd,e⟩⟩
  rw [(maximum_all hp).2.1,(small_orders hp (by omega) lo sum hg).2.2]
  simp only [show ¬ 9 ≤ h.length by omega,show h.length ≠ 9 by omega,
    false_and,false_or,or_false]

/-- Every admissible list can be realized at the uniform worst budget. -/
theorem realization_all {h : List ℕ} (hp : 4 ≤ h.length)
    (lo : ∀ i ∈ h, 3 ≤ i) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    Planaric (h ++ List.replicate (allBound h.length) 2) := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (show 0 < h.length by omega)
  have pos : ∃ a ∈ h, 0 < a := ⟨x,hx,by have := lo x hx; omega⟩
  have ok := (Budget.minimum_iff pos (minimum_all hp lo sum hg) _).mpr
    (threshold_upper_all hp lo sum hg)
  simp only [Budget.Feasible,List.replicate_zero,List.append_nil] at ok
  exact (planaric_perm List.perm_append_comm).mp ok

/-- The set of possible minima has no gaps, including at order seven. -/
theorem spectrum_all {p m : ℕ} (hp : 4 ≤ p) :
    m ∈ budgets p ↔ m ≤ allBound p := by
  obtain ⟨greatest,_,_⟩ := maximum_all hp
  refine ⟨fun hm => greatest.2 hm,fun hm => ?_⟩
  by_cases top : m = allBound p
  · exact top.symm ▸ greatest.1
  have le : m ≤ (p-4)/2 := by unfold allBound at hm top; split_ifs at hm top <;> omega
  exact ⟨_,fixed_order_spectrum hp le⟩

#print axioms realization_all
#print axioms spectrum_all
#print axioms maximum_all
#print axioms classification_all
end HalfBound.Strict
