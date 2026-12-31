import RevisionFlow
import PartitionInput

/-!
§3.1. Resolve every low vertex to just one incident item and its bin.
The item upper bounds sum to exactly the number of low vertices. Hence
this arbitrary choice fills all item bounds simultaneously. A bin with
three items of total weight W needs 4W+6 low neighbours. The upper bound
4B+9 leaves fewer than four units of slack, forcing W ≤ B.
-/
namespace Recognition.RevisionFlow
open Layers Reduction SATBridge

theorem load (I : Instance) (h : Valid I) {d : List Nat} (M : Model d) (L : Finset Nat)
    (size : L.card = 4*(I.bins*I.capacity)+6*I.bins)
    (item : Fin I.weights.length → Nat) (root : Fin I.bins → Nat)
    (owner : Fin I.weights.length → Fin I.bins)
    (three : ∀ r, (Finset.univ.filter (fun i => owner i = r)).card = 3)
    (ic : ∀ i, (nb M L (item i)).card ≤ 4*I.weights[i]+2)
    (rc : ∀ r, (nb M L (root r)).card ≤ 4*I.capacity+9)
    (all : ∀ x∈L, ∃ i, M.edge x (item i) ∧ M.edge x (root (owner i))) :
    ThreePartition I := by
  classical
  have pos := h.1
  have num := h.2.1
  let claim (x : Nat) : Fin I.weights.length :=
    if hx : x ∈ L then Classical.choose (all x hx) else ⟨0,by omega⟩
  have links (x : Nat) (hx : x ∈ L) :
      M.edge x (item (claim x)) ∧ M.edge x (root (owner (claim x))) := by
    simp only [claim,hx]
    exact Classical.choose_spec (all x hx)
  let parts (i : Fin I.weights.length) := L.filter (fun x => claim x = i)
  have upper (i) (_ : i ∈ Finset.univ) : (parts i).card ≤ 4*I.weights[i]+2 := by
    refine le_trans (Finset.card_le_card ?_) (ic i)
    intro x hx
    obtain ⟨hL,rfl⟩ := Finset.mem_filter.mp hx
    exact (mem_nb M).mpr ⟨hL,edge_sym M (links x hL).1⟩
  have total : (∑ i : Fin I.weights.length, I.weights[i]) = I.bins * I.capacity := by
    rw [← h.2.2.1,← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  have used : (∑ i, (parts i).card) = L.card :=
    (Finset.card_eq_sum_card_fiberwise (s:=L) (t:=Finset.univ) (f:=claim)
      (fun _ _ => Finset.mem_univ _)).symm
  have each := (Finset.sum_eq_sum_iff_of_le upper).mp (by
    rw [used,Finset.sum_add_distrib,←Finset.mul_sum,total,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    omega)
  have bins (r : Fin I.bins) (_ : r ∈ Finset.univ) :
      (∑ i ∈ fiber owner r, I.weights[i]) ≤ I.capacity := by
    let B := L.filter (fun x => owner (claim x) = r)
    have limit : B.card ≤ 4*I.capacity+9 := by
      refine le_trans (Finset.card_le_card ?_) (rc r)
      intro x hx
      obtain ⟨hL,rfl⟩ := Finset.mem_filter.mp hx
      exact (mem_nb M).mpr ⟨hL,edge_sym M (links x hL).2⟩
    have eq : (∑ i ∈ fiber owner r, (parts i).card) = B.card := by
      simp only [parts,B,Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [fiber]
    rw [Finset.sum_congr rfl (fun i _ => each i (Finset.mem_univ _)),
      Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      show (fiber owner r).card = 3 from three r,smul_eq_mul] at eq
    omega
  refine (indexed_assignment I).mpr ⟨owner,fun r => ⟨three r,?_⟩⟩
  apply (Finset.sum_eq_sum_iff_of_le bins).mp _ r (Finset.mem_univ _)
  unfold fiber
  rw [Finset.sum_fiberwise,total,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin]

end Recognition.RevisionFlow

#print axioms Recognition.RevisionFlow.load
