import RevisionSeparated
import RevisionFlow

/-! Recovering each item's owner from the cap classes of §3.1. -/
namespace Recognition.RevisionFlow
open Reduction RevisionBase Layers RevisionMatching

def low (I : Instance) := Finset.Ico (startA I) (startI I)
def tips (I : Instance) := Finset.Ico (startY I) (startX2 I)
def item (I : Instance) (i : Fin I.weights.length) := startI I + i.val
def root (I : Instance) (r : Fin I.bins) := startR I + r.val

theorem class_perm (I : Instance) (h : Valid I) (M : Model (q I))
    (matches' : Matches (inst I h) M.edge) (c : Nat) (hc : c < 8) :
    ∃ σ : Equiv.Perm (Fin (width I c)), ∀ j, M.edge (left I c + j.val) (right I c + (σ j).val) := by
  classical
  obtain ⟨f,g,pf,pg,link⟩ := matches' c hc
  let G := EliminationResult.matchingClass (inst I h) c
  have pick (i : Fin (width I c)) : ∃ a ∈ G, f a = left I c + i.val :=
    List.mem_map.mp (pf.mem_iff.mpr ((left_mem I h hc).mpr (by omega)))
  choose a mem val using pick
  have side (i) : right I c ≤ g (a i) ∧ g (a i) < right I c + width I c :=
    (right_mem I h hc).mp (pg.mem_iff.mp (List.mem_map.mpr ⟨a i,mem i,rfl⟩))
  let σ (i) : Fin (width I c) := ⟨g (a i)-right I c,by have := side i; omega⟩
  have eq (i) : right I c + (σ i).val = g (a i) :=
    Nat.add_sub_of_le (side i).1
  have nd : (Side (inst I h) c true).Nodup := by
    rw [right_side I h hc]; exact List.nodup_range'
  have inj : Function.Injective σ := by
    intro i j e
    have same : g (a i) = g (a j) := by rw [←eq i,←eq j,e]
    have aa := List.inj_on_of_nodup_map (pg.nodup_iff.mpr nd) (mem i) (mem j) same
    have v := congrArg f aa
    rw [val,val] at v
    exact Fin.ext (Nat.add_left_cancel v)
  refine ⟨Equiv.ofBijective σ ⟨inj,Finite.injective_iff_surjective.mp inj⟩,fun j => ?_⟩
  change M.edge _ (right I c + (σ j).val)
  rw [eq,←val]
  exact link _ (mem j)

theorem low_card (I : Instance) : (low I).card = 4*(I.bins*I.capacity)+6*I.bins := by
  simp [low,startI,startX3,startX2,startY,startX1,startX0,mass]
  omega

private def first (I : Instance) :=
  core I.bins ++ List.replicate (3*I.bins + 2*mass I) 4
private def caps (I : Instance) := first I ++ List.replicate (3*I.bins) 3
private def body (I : Instance) := caps I ++ List.replicate (2*mass I) 4
private def items (I : Instance) := body I ++ I.weights.map (fun w => 5+4*w)
private theorem first_len (I : Instance) : (first I).length = startY I := by
  simp [first,core_length,startY,startX1,startX0,startA]
  omega
private theorem caps_len (I : Instance) : (caps I).length = startX2 I := by
  simp [caps,first_len,startX2]
private theorem body_len (I : Instance) : (body I).length = startI I := by
  simp [body,caps_len,startI,startX3]
  omega
private theorem items_len (I : Instance) (h : Valid I) : (items I).length = startR I := by
  simp [items,body_len,h.2.1,startR]

theorem low_deg (I : Instance) (h : Valid I) (x : Nat) (hx : x ∈ low I) :
    (q I)[x]?.getD 0 = if x ∈ tips I then 3 else 4 := by
  obtain ⟨l,r⟩ := Finset.mem_Ico.mp hx
  change (items I ++ List.replicate I.bins (12+4*I.capacity))[x]?.getD 0 = _
  rw [List.getElem?_append_left (by rw [items_len I h,startR]; omega),
    items,List.getElem?_append_left (by rw [body_len]; exact r),body]
  by_cases lt : x < startX2 I
  · rw [List.getElem?_append_left (by rw [caps_len]; exact lt),caps]
    by_cases before : x < startY I
    · rw [List.getElem?_append_left (by rw [first_len]; exact before),first,
        List.getElem?_append_right (by rw [core_length]; exact l),
        List.getElem?_replicate,core_length]
      simp only [tips,Finset.mem_Ico]
      simp only [startY,startX1,startX0,startA] at *
      simp [show x-(4*I.bins+3) < 3*I.bins+2*mass I by omega,show ¬ (4*I.bins+3+3*I.bins+mass I+mass I ≤ x) by omega]
    · rw [List.getElem?_append_right (by rw [first_len]; omega),List.getElem?_replicate,first_len]
      simp only [tips,Finset.mem_Ico,startX2] at *
      split_ifs <;> first | rfl | omega
  · rw [List.getElem?_append_right (by rw [caps_len]; omega),List.getElem?_replicate,caps_len]
    simp only [tips,Finset.mem_Ico,startI,startX3] at *
    split_ifs <;> first | rfl | omega

theorem item_deg (I : Instance) (h : Valid I) (i : Fin I.weights.length) :
    (q I)[item I i]?.getD 0 = 5+4*I.weights[i] := by
  change (items I ++ List.replicate I.bins (12+4*I.capacity))[startI I+i.val]?.getD 0 = _
  rw [List.getElem?_append_left (by rw [items_len I h,startR,← h.2.1]; omega),items,
    List.getElem?_append_right (by rw [body_len]; omega),body_len,Nat.add_sub_cancel_left,
    List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

theorem root_deg (I : Instance) (h : Valid I) (r : Fin I.bins) :
    (q I)[root I r]?.getD 0 = 12+4*I.capacity := by
  change (items I ++ List.replicate I.bins (12+4*I.capacity))[startR I+r.val]?.getD 0 = _
  rw [List.getElem?_append_right (by rw [items_len I h]; omega),items_len I h,
    Nat.add_sub_cancel_left,List.getElem?_replicate,ite_eq_left_iff.mpr (by intro hr; exact (hr r.isLt).elim)]
  rfl

/-- For each of three cap classes, match a bin to the offset of its
unique cap within the full cap interval. -/
private theorem cap_perm (I : Instance) (h : Valid I) (M : Model (q I))
    (matches' : Matches (inst I h) M.edge) :
    ∃ π : Fin 3 × Fin I.bins ≃ Fin (3*I.bins),
      ∀ a r, M.edge (startY I + (π (a,r)).val) (root I r) := by
  obtain ⟨u,hu⟩ := class_perm I h M matches' 5 (by decide)
  obtain ⟨v,hv⟩ := class_perm I h M matches' 6 (by decide)
  obtain ⟨w,hw⟩ := class_perm I h M matches' 7 (by decide)
  let perm : Fin 3 → Equiv.Perm (Fin I.bins) := ![u,v,w]
  let π := (Equiv.prodCongrRight fun a => (perm a).symm).trans finProdFinEquiv
  refine ⟨π,fun a r => ?_⟩
  change M.edge (startY I + (((perm a).symm r).val + I.bins*a.val)) (root I r)
  fin_cases a
  · have e := hu (u.symm r)
    rw [u.apply_symm_apply r] at e
    simp [perm,root,left,right] at e ⊢; exact e
  · have e := hv (v.symm r)
    rw [v.apply_symm_apply r] at e
    simp [perm,root,left,right,add_assoc,add_comm,add_left_comm] at e ⊢; exact e
  · have e := hw (w.symm r)
    rw [w.apply_symm_apply r] at e
    simp [perm,root,left,right,add_assoc,add_comm,add_left_comm,mul_comm] at e ⊢; exact e

theorem owners (I : Instance) (h : Valid I) (M : Model (q I))
    (matches' : Matches (inst I h) M.edge) :
    ∃ owner : Fin I.weights.length → Fin I.bins,
      (∀ r, (Finset.univ.filter (fun i => owner i = r)).card = 3) ∧
      (∀ x ∈ tips I, ∃ i, M.edge x (item I i) ∧ M.edge x (root I (owner i))) := by
  obtain ⟨π,hπ⟩ := cap_perm I h M matches'
  obtain ⟨σ,hσ⟩ := class_perm I h M matches' 4 (by decide)
  let labels : Fin 3 × Fin I.bins ≃ Fin I.weights.length :=
    π.trans (σ.trans (finCongr h.2.1.symm))
  let owner : Fin I.weights.length → Fin I.bins := fun i => (labels.symm i).2
  have own (a r) : owner (labels (a,r)) = r := by simp [owner]
  refine ⟨owner,?_,?_⟩
  · intro r
    have e : Finset.univ.filter (fun i => owner i = r) =
        Finset.univ.image (fun a => labels (a,r)) := by
      ext i
      constructor
      · intro hi
        obtain ⟨_,eq⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_image.mpr ⟨(labels.symm i).1,Finset.mem_univ _,?_⟩
        rw [←eq]
        exact labels.apply_symm_apply i
      · intro hi
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,own a r⟩
    rw [e,Finset.card_image_of_injective _ (fun _ _ eq => (Prod.mk.inj (labels.injective eq)).1),
      Finset.card_univ,Fintype.card_fin]
  · intro x hx
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp hx
    unfold startX2 at r
    let j : Fin (3*I.bins) := ⟨x-startY I,by omega⟩
    obtain ⟨⟨a,r⟩,e⟩ := π.surjective j
    have ex : x = startY I + (π (a,r)).val := by rw [e]; exact (Nat.add_sub_of_le l).symm
    rw [ex]
    refine ⟨labels (a,r),hσ (π (a,r)),?_⟩
    rw [own]
    exact hπ a r

end Recognition.RevisionFlow

#print axioms Recognition.RevisionFlow.owners
