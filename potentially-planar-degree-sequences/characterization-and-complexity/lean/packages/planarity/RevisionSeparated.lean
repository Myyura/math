import RevisionBase
import RevisionMatching

/-! The classes in the matching encoder give exactly the eight pairs of
intervals in §3.1.  Candidate pairs in different classes are disjoint
even if one allows arbitrary permutations on either side. -/
namespace Recognition.RevisionBase
open Reduction EliminationResult RevisionMatching

theorem left_side (I : Instance) (h : Valid I) {c : Nat} (hc : c < 8) :
    Side (inst I h) c false = List.range' (left I c) (width I c) := by
  change (matchingClass (inst I h) c).map (Edge.left ∘ Mark.edge) = _
  rw [← List.map_map, class_edges _ _ hc, group, List.map_map, List.range'_eq_map_range]
  rfl

theorem right_side (I : Instance) (h : Valid I) {c : Nat} (hc : c < 8) :
    Side (inst I h) c true = List.range' (right I c) (width I c) := by
  change (matchingClass (inst I h) c).map (Edge.right ∘ Mark.edge) = _
  rw [← List.map_map, class_edges _ _ hc, group, List.map_map, List.range'_eq_map_range]
  rfl

theorem left_mem (I : Instance) (h : Valid I) {c x : Nat} (hc : c < 8) :
    x ∈ Side (inst I h) c false ↔ left I c ≤ x ∧ x < left I c + width I c := by
  rw [left_side _ _ hc, List.mem_range']
  simp only [one_mul]
  exact ⟨by rintro ⟨i,hi,rfl⟩; omega, fun a => ⟨x-left I c,by omega,by omega⟩⟩

theorem right_mem (I : Instance) (h : Valid I) {c y : Nat} (hc : c < 8) :
    y ∈ Side (inst I h) c true ↔ right I c ≤ y ∧ y < right I c + width I c := by
  rw [right_side _ _ hc, List.mem_range']
  simp only [one_mul]
  exact ⟨by rintro ⟨i,hi,rfl⟩; omega, fun a => ⟨y-right I c,by omega,by omega⟩⟩

theorem separated (I : Instance) (h : Valid I) : Separated (inst I h) where
  ordered := by
    intro c hc x hx y hy
    exact lt_of_lt_of_le ((left_mem _ _ hc).mp hx).2
      ((intervals I hc).1.trans ((right_mem _ _ hc).mp hy).1)
  apart := fun _ hc _ hd _ xc xd _ yc yd =>
    apart I hc hd ((left_mem _ _ hc).mp xc) ((left_mem _ _ hd).mp xd)
      ((right_mem _ _ hc).mp yc) ((right_mem _ _ hd).mp yd)

#print axioms separated

end Recognition.RevisionBase
