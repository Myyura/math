import RevisionConstruction
import RevisionConnectivity
import RevisionConverse

/-! The actual nineteen-round reduction of the recognition manuscript.
Both implications refer to the same list of ordinary unlabelled degrees.
The output has no edge prescription or externally supplied packing. -/
namespace Recognition.RevisionReduction
open Reduction RevisionBase RevisionMatching Layers SparseBoundary

theorem bins (I : Instance) (h : Valid I) :
    (∃ S : Model (q I), Matches (inst I h) S.edge) ↔ ThreePartition I := by
  constructor
  · rintro ⟨S,a⟩
    exact RevisionFlow.converse I h S a
  · intro p
    obtain ⟨S,_,a⟩ := RevisionConstruction.forward I h p
    exact ⟨S,a⟩

def result (I : Instance) := if h : Valid I then row (inst I h) else malformedOutput

theorem yes (I : Instance) (h : Valid I) :
    Planaric (row (inst I h)) ↔ ThreePartition I :=
  (RevisionMatching.planar_iff _ (base_valid I h) (separated I h)).trans (bins I h)

theorem stacked_yes (I : Instance) (h : Valid I) (p : ThreePartition I) :
    HasStackedRealization (row (inst I h)) := by
  obtain ⟨S,t,a⟩ := RevisionConstruction.forward I h p
  exact RevisionMatching.stacked _ (base_valid I h) (separated I h) S t a

theorem connected (I : Instance) (h : Valid I) : Promise.ThreeConnectedRow (row (inst I h)) :=
  three_connected _ (base_valid I h) (RevisionConnectivity.connected I h)

theorem promised (I : Instance) :
    TableValid (result I) ∧ Promise.ThreeConnectedRow (result I) ∧
    (Planaric (result I) ↔ Valid I ∧ ThreePartition I) ∧
    (Planaric (result I) → HasStackedRealization (result I)) := by
  unfold result
  split
  · rename_i h
    exact ⟨valid _ (base_valid I h),connected I h,(yes I h).trans (and_iff_right h).symm,
      fun p => stacked_yes I h ((yes I h).mp p)⟩
  · rename_i h
    have v := reduce_promise I
    have c := StackedGraph.reduction_three_connected I
    rw [reduce_invalid I h] at v c
    exact ⟨v,c,iff_of_false Promise.malformed_no (fun p => h p.1),
      fun p => (Promise.malformed_no p).elim⟩

theorem graphic (I : Instance) (h : Valid I) : Graphic (row (inst I h)) := by
  obtain ⟨G,r,_⟩ := (connected I h).2
  exact ⟨G,r⟩

/-- The source length is measured in unary. Every unary output entry
also has a terminating zero, so the last equality counts actual bits. -/
theorem size (I : Instance) (h : Valid I) :
    (program (inst I h)).length = 19 ∧
    s I ≤ (result I).length ∧ (result I).length ≤ 3^19 * s I ∧
    4*(I.bins*I.capacity) ≤ (result I).length ∧
    (result I).length ≤ (3^19 * 21)*(I.bins*I.capacity) ∧
    (Wire.unary (result I)).length + 12 = 7*(result I).length := by
  have v := (promised I).1.2.1
  rw [Wire.unary_length]
  have n : (inst I h).degrees.length = s I := q_length I h
  obtain ⟨l,a,b⟩ := linear _ (colours I h)
  rw [n] at a b
  have eq : result I = row (inst I h) := by simp [result,h]
  rw [← eq] at a b
  have m := h.1
  have len := h.2.1
  have r := h.2.2.2 I.weights[0] (List.getElem_mem (by omega))
  have le : I.bins ≤ I.bins * I.capacity := Nat.le_mul_of_pos_right _ (by omega)
  unfold s mass at a b
  exact ⟨l,a,by unfold s mass; omega,by omega,by omega,by omega⟩

end Recognition.RevisionReduction
