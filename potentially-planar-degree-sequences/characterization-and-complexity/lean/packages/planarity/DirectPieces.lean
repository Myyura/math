import BlockRouting
import OrbitTable

/-! Recover the connected piece of each incidence vertex from the
decoded base sites and spoke relation. The block representative is the
first member of its row in index order. All members lead to the same
spoke component, independently of the representative used by a proof. -/
namespace Recognition.DirectPieces
open Finset StateIso SparseCompare PlanarDegrees.Frontier

def spokes (link : Fin m → Fin m → Bool) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i =>
    ((List.finRange m).filter (link i)).map (fun j => (i,j))

private theorem spoke_iff {link : Fin m → Fin m → Bool} {i j : Fin m} :
    (i,j) ∈ spokes link ↔ link i j = true := by
  simp [spokes]

def component (link : Fin m → Fin m → Bool) :=
  OrbitTable.key (OrbitTable.run (List.finRange m) (spokes link))

theorem component_iff {link : Fin m → Fin m → Bool} {R : Fin m → Fin m → Prop}
    (symm : ∀ i j, R i j → R j i) (hl : ∀ i j, link i j = true ↔ R i j) (x y : Fin m) :
    component link x = component link y ↔ Walk R x y := by
  let s : Setoid (Fin m) := ⟨Walk R, fun _ => .refl, fun h => h.symm symm, fun h k => h.trans k⟩
  apply OrbitTable.generated (List.finRange m) List.mem_finRange (spokes link) s
  · rintro ⟨i,j⟩ h
    exact Walk.step Walk.refl ((hl i j).mp (spoke_iff.mp h))
  · intro r hr a b h
    change Walk R a b at h
    induction h with
    | refl => exact r.refl _
    | @step u v _ e ih => exact r.trans ih (hr (u,v) (spoke_iff.mpr ((hl u v).mpr e)))

def representative (s : Finset (Fin n)) :=
  (List.finRange n).find? (fun i => decide (i ∈ s))

private theorem representative_mem {s : Finset (Fin n)} (ne : s ≠ ∅) :
    ∃ i ∈ s, representative s = some i := by
  unfold representative
  cases h : (List.finRange n).find? (fun i => decide (i ∈ s)) with
  | none =>
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
    exact False.elim (List.find?_eq_none.mp h i (List.mem_finRange i) (decide_eq_true hi))
  | some i =>
    have hi := List.find?_some h
    exact ⟨i,of_decide_eq_true hi,rfl⟩

/-- Option-valued sites allow decoding to be total even when an input
does not provide a site for every base vertex. -/
def pieces (A : Colored n) (site : Fin n → Option (Fin m)) (link : Fin m → Fin m → Bool) :
    Fin (n+(blocks A).length) → Finset (Fin m) :=
  let key := component link
  fun v => match finSumFinEquiv.symm v with
  | .inl i => match site i with
    | some x => {x}
    | none => ∅
  | .inr b => match (representative ((blocks A).get b)).bind site with
    | some x => univ.filter fun y => key x = key y
    | none => ∅

theorem model {A : Colored n} {H : Colored m} (P : BlockRouting.Routes A H c)
    {site : Fin n → Option (Fin m)} {link : Fin m → Fin m → Bool}
    (hs : ∀ i, site i = some (P.site i)) (hl : ∀ i j, link i j = true ↔ P.link i j) :
    ∃ M : MinorWidth.Model (graph A) H (c+1), M.pieces = pieces A site link := by
  obtain ⟨M, base, block⟩ := BlockRouting.model_spec A H P
  refine ⟨M,funext (fun v => ?_)⟩
  obtain ⟨v,rfl⟩ := (@finSumFinEquiv n (blocks A).length).surjective v
  cases v with
  | inl i =>
    rw [base]
    simp [pieces,hs]
  | inr b =>
    obtain ⟨i,eq,reg⟩ := block b
    obtain ⟨j,hj,pick⟩ := representative_mem ((block_mem A _).mp (List.get_mem (blocks A) b)).1
    have walk := ((P.rows i j).mp (eq ▸ hj)).2.2
    ext x
    rw [reg]
    simp only [pieces,Equiv.symm_apply_apply,pick,Option.bind_some,hs,
      mem_filter,mem_univ,true_and,component_iff P.symm hl]
    exact ⟨fun h => (walk.symm P.symm).trans h, fun h => walk.trans h⟩

end Recognition.DirectPieces
