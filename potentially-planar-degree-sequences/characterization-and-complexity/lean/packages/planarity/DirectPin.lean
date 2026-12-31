import DirectSites

/-! Locate incidence vertices in the retained auxiliary graph. For either
orientation of a side, any midpoint incident with both endpoints has the
same underlying site. -/
namespace Recognition.DirectPin
open PlanarDegrees.Frontier PlanarDegrees.FrontierStep
open Overlay OverlayCoverage OverlayRead BoundaryState MarkedPlane DirectSites

private def midpoint (C : View) (a b d : Fin C.ribbon.length) : Bool :=
  (tag C d == 1 || tag C d == 2) && C.edgeBetween a d && C.edgeBetween b d

def locate (C : View) : StateIncidence.Item n → Option (Fin (ids C).length)
  | .inl x => (activeReps C)[x.val]?.bind (address C)
  | .inr (x,y) => do
    let a ← (activeReps C)[x.val]?
    let b ← (activeReps C)[y.val]?
    let d ← (List.finRange _).find? (midpoint C a b)
    address C d

theorem vertex (N : Naming fs s n C L)
    {E : Fin (ids C).length ≃ Nodes fs s}
    (lab : ∀ i, E i = L.tail ((ids C).get i))
    (x : Fin n) (h : live s (N.perm x).val) :
    ∃ u, locate C (Sum.inl x) = some u ∧ (E u).val = .vertex (N.perm x).val := by
  obtain ⟨a,am⟩ := is_live N h
  refine ⟨E.symm (L.tail a),?_,?_⟩
  · simp [locate,am,address_spec L lab]
  · rw [E.apply_symm_apply]; exact is_slot N am

private theorem midpoint_iff (L : Labels fs s C.ribbon.length C)
    {a b : Fin C.ribbon.length} {x y : Nat}
    (ax : (L.tail a).val = .vertex x) (by_ : (L.tail b).val = .vertex y)
    (ne : x ≠ y) (d : Fin C.ribbon.length) :
    midpoint C a b d = true ↔ ∃ e, (L.tail d).val = .point e ∧ ends e x y := by
  have mark : tag C d = (role s (L.tail d).val).val := by simp [tag,(L.marks _).1]
  simp only [midpoint,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,mark,L.links]
  cases hd : (L.tail d).val with
  | vertex v => simp [role]
  | centre p => simp [role]
  | point e =>
    rw [primal _ _ ax hd,primal _ _ by_ hd]
    by_cases pend : e ∈ s.pending <;> simp [role,pend,touches,ends] <;> grind

theorem side (N : Naming fs s n C L)
    {E : Fin (ids C).length ≃ Nodes fs s}
    (lab : ∀ i, E i = L.tail ((ids C).get i)) (p : QuotientDP.Side n)
    (h : has (retained s) (N.perm p.1).val (N.perm p.2).val) :
    ∃ u e, locate C (Sum.inr p) = some u ∧ (E u).val = .point e ∧
      ends e (N.perm p.1).val (N.perm p.2).val := by
  obtain ⟨ne,hx,hy⟩ := scope s (retained s) (fun _ h => h) h
  obtain ⟨a,am⟩ := is_live N hx
  obtain ⟨b,bm⟩ := is_live N hy
  have iff_ := midpoint_iff L (is_slot N am) (is_slot N bm) ne
  cases eq : (List.finRange _).find? (midpoint C a b) with
  | none =>
    obtain ⟨e,mem,ends_⟩ := h
    obtain ⟨d,hd⟩ := L.onto ⟨.point e,pin_in mem⟩
    exact False.elim (List.find?_eq_none.mp eq d (List.mem_finRange _)
      ((iff_ d).mpr ⟨e,congrArg Subtype.val hd,ends_⟩))
  | some d =>
    obtain ⟨e,ed,ends_⟩ := (iff_ d).mp (List.find?_some eq)
    refine ⟨E.symm (L.tail d),e,?_,?_,ends_⟩
    · simp [locate,am,bm,eq,address_spec L lab]
    · rw [E.apply_symm_apply]; exact ed

end Recognition.DirectPin
