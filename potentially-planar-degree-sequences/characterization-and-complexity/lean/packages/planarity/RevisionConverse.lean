import RevisionOwners
import RevisionLoad
import RevisionStrips

/-! Converse of Lemma 3.1 for the actual numbered table of the manuscript. -/
namespace Recognition.RevisionFlow
open Reduction RevisionBase Layers RevisionMatching

private def jump {n : Nat} (a b : Nat) (σ : Equiv.Perm (Fin n)) (x : Nat) : Nat :=
  if h : x-a < n then b + (σ ⟨x-a,h⟩).val else b

private theorem jump_range {n : Nat} {a b : Nat} (σ : Equiv.Perm (Fin n)) {x}
    (lo : a ≤ x) (hi : x < a+n) :
    b ≤ jump a b σ x ∧ jump a b σ x < b+n := by
  have d : x-a < n := by omega
  simp only [jump,dite_eq_left d]
  omega

private theorem jump_inj {n : Nat} {a b : Nat} (σ : Equiv.Perm (Fin n)) {x y}
    (lo : a ≤ x) (hi : x < a+n) (lo' : a ≤ y) (hi' : y < a+n)
    (e : jump a b σ x = jump a b σ y) : x = y := by
  have d : x-a < n := by omega
  have d' : y-a < n := by omega
  simp only [jump,dite_eq_left d,dite_eq_left d',Nat.add_left_cancel_iff] at e
  have eq := σ.injective (Fin.ext e)
  have : x-a = y-a := congrArg Fin.val eq
  omega

private theorem jump_edge {n : Nat} {a b : Nat} {d} {M : Model d}
    {σ : Equiv.Perm (Fin n)} (link : ∀ i, M.edge (a+i.val) (b+(σ i).val)) {x}
    (lo : a ≤ x) (hi : x < a+n) : M.edge x (jump a b σ x) := by
  have hx : x-a < n := by omega
  have h := link ⟨_,hx⟩
  simp only [Nat.add_sub_of_le lo] at h
  simpa only [jump,dite_eq_left hx] using h

private def stage (I : Instance) (x : Nat) :=
  if x < startX1 I then 0 else if x < startX2 I then 1 else if x < startX3 I then 2 else 3

set_option maxHeartbeats 1000000 in
theorem strips (I : Instance) (h : Valid I) (M : Model (q I))
    (tested : Matches (inst I h) M.edge) : Nonempty (Strips M (low I) (tips I)) := by
  obtain ⟨f,hf⟩ := class_perm I h M tested 0 (by decide)
  obtain ⟨g,hg⟩ := class_perm I h M tested 1 (by decide)
  obtain ⟨u,hu⟩ := class_perm I h M tested 2 (by decide)
  obtain ⟨v,hv⟩ := class_perm I h M tested 3 (by decide)
  change Equiv.Perm (Fin (3*I.bins+mass I)) at f
  change Equiv.Perm (Fin (mass I)) at g
  change Equiv.Perm (Fin (mass I)) at u
  change Equiv.Perm (Fin (mass I)) at v
  change ∀ j : Fin (3*I.bins+mass I), M.edge (startA I+j.val) (startX1 I+(f j).val) at hf
  change ∀ j : Fin (mass I), M.edge (startX1 I+j.val) (startX2 I+(g j).val) at hg
  change ∀ j : Fin (mass I), M.edge (startX2 I+j.val) (startX3 I+(u j).val) at hu
  change ∀ j : Fin (mass I), M.edge (startX0 I+j.val) (startX3 I+(v j).val) at hv
  have hw (j : Fin (mass I)) : M.edge (startX3 I+j.val) (startX0 I+(v.symm j).val) := by
    simpa only [Equiv.apply_symm_apply] using edge_sym M (hv (v.symm j))
  let a := jump (startA I) (startX1 I) f
  let b := jump (startX1 I) (startX2 I) g
  let c := jump (startX2 I) (startX3 I) u
  let e := jump (startX3 I) (startX0 I) v.symm
  let s (x : Nat) := if x < startX1 I then a x else if x < startX2 I then b x
    else if x < startX3 I then c x else e x
  have a0 : startX0 I = startA I + 3*I.bins := rfl
  have a1 : startX1 I = startX0 I + mass I := rfl
  have a2 : startY I = startX1 I + mass I := rfl
  have a3 : startX2 I = startY I + 3*I.bins := rfl
  have a4 : startX3 I = startX2 I + mass I := rfl
  have a5 : startI I = startX3 I + mass I := rfl
  have ranges (x) (hx : x ∈ low I \ tips I) :
      (startA I ≤ x ∧ x < startX1 I ∧ s x = a x ∧ startX1 I ≤ s x ∧ s x < startX2 I) ∨
      (startX1 I ≤ x ∧ x < startY I ∧ s x = b x ∧ startX2 I ≤ s x ∧ s x < startX3 I) ∨
      (startX2 I ≤ x ∧ x < startX3 I ∧ s x = c x ∧ startX3 I ≤ s x ∧ s x < startI I) ∨
      (startX3 I ≤ x ∧ x < startI I ∧ s x = e x ∧ startX0 I ≤ s x ∧ s x < startX1 I) := by
    simp only [low,tips,Finset.mem_sdiff,Finset.mem_Ico] at hx
    unfold s
    split
    · have r := jump_range (a := startA I) (b := startX1 I) f (x := x) (by omega) (by omega)
      exact .inl ⟨by omega,by omega,rfl,r.1,by unfold a; omega⟩
    split
    · have r := jump_range (a := startX1 I) (b := startX2 I) g (x := x) (by omega) (by omega)
      exact .inr (.inl ⟨by omega,by omega,rfl,r.1,r.2⟩)
    split
    · have r := jump_range (a := startX2 I) (b := startX3 I) u (x := x) (by omega) (by omega)
      exact .inr (.inr (.inl ⟨by omega,by omega,rfl,r.1,r.2⟩))
    · have r := jump_range (a := startX3 I) (b := startX0 I) v.symm (x := x) (by omega) (by omega)
      exact .inr (.inr (.inr ⟨by omega,by omega,rfl,r.1,r.2⟩))
  refine ⟨⟨s,stage I,?_,?_,?_,?_⟩⟩
  · intro x hx
    have := ranges x hx
    apply Finset.mem_Ico.mpr
    omega
  · intro x hx
    rcases ranges x hx with h|h|h|h
    · rw [h.2.2.1]; exact jump_edge hf h.1 (by omega)
    · rw [h.2.2.1]; exact jump_edge hg h.1 h.2.1
    · rw [h.2.2.1]; exact jump_edge hu h.1 h.2.1
    · rw [h.2.2.1]; exact jump_edge hw h.1 h.2.1
  · intro x hx y hy eq
    rcases ranges x hx with r|r|r|r <;>
      rcases ranges y hy with z|z|z|z <;> try omega
    all_goals
      rw [r.2.2.1,z.2.2.1] at eq
      exact jump_inj _ r.1 (by omega) z.1 (by omega) eq
  · intro x hx
    have := ranges x hx
    unfold stage advance
    split_ifs <;> omega

/-- The eight simultaneous matchings recover an occurrence-indexed
packing from *every* triangular map with the prescribed degree list. -/
theorem converse (I : Instance) (h : Valid I) (M : Model (q I))
    (tested : Matches (inst I h) M.edge) : ThreePartition I := by
  obtain ⟨P⟩ := strips I h M tested
  obtain ⟨f,three,caps⟩ := owners I h M tested
  have m := h.1
  have num := h.2.1
  have len := q_length I h
  unfold s at len
  have eq : startI I = 4*mass I + 10*I.bins + 3 := by
    unfold startI startX3 startX2 startY startX1 startX0 startA
    omega
  have sub : low I ⊆ Finset.range (q I).length := by
    intro x hx
    have := Finset.mem_Ico.mp hx
    exact Finset.mem_range.mpr (by omega)
  have tip : tips I ⊆ low I := by
    intro x hx
    simp only [tips,low,Finset.mem_Ico,startI,startX3,startX2,startY,startX1,startX0] at *
    omega
  have size : (low I).card + 4 ≤ (q I).length := by
    rw [low_card]; unfold mass at len; omega
  have ne : (tips I).Nonempty := ⟨startY I,Finset.mem_Ico.mpr ⟨le_rfl,by unfold startX2; omega⟩⟩
  have item_hi (i) : item I i ∉ low I := by
    simp only [item,low,Finset.mem_Ico]; omega
  have root_hi (r) : root I r ∉ low I := by
    simp only [root,startR,low,Finset.mem_Ico]; omega
  obtain ⟨closed,minimum⟩ := rigid_edges P (q_valid I h) sub tip size (low_deg I h)
  have all := endpoints P closed sub (low_deg I h) ne tip (item I) (fun i => root I (f i))
    item_hi (fun i => root_hi _) caps
  apply load I h M _ (low_card I) (item I) (root I) f three _ _ all
  · intro i
    have hi : item I i < (q I).length := by unfold item; omega
    have := minimum _ hi (item_hi i)
    rw [item_deg I h] at this
    omega
  · intro r
    have hr : root I r < (q I).length := by unfold root startR; omega
    have := minimum _ hr (root_hi r)
    rw [root_deg I h] at this
    omega

end Recognition.RevisionFlow
