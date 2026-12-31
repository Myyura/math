import ShadowRoutes

/-! Number all auxiliary sites of a decoded ribbon, not just its active
vertices. A site's address is the unique retained representative of its
dart orbit. The spoke relation is read from the roles and retained edges. -/
namespace Recognition.DirectSites
open PlanarDegrees.Frontier MarkedPlane Overlay OverlayCoverage OverlayRead

def ids (C : View) :=
  BoundaryState.unique (fun x : Fin C.ribbon.length => (C.vertexKey x).val) (List.finRange _)

def host (C : View) : StateIso.Colored (ids C).length :=
  ⟨fun _ => 0, fun i j => C.edgeBetween ((ids C).get i) ((ids C).get j)⟩

private def oriented (a b : Nat) : Bool := a == 3 && (b == 1 || b == 2)

def strand (C : View) (i j : Fin (ids C).length) : Bool :=
  let a := tag C ((ids C).get i)
  let b := tag C ((ids C).get j)
  (host C).edge i j && (oriented a b || oriented b a)

def address (C : View) (x : Fin C.ribbon.length) : Option (Fin (ids C).length) :=
  (List.finRange (ids C).length).find? fun i =>
    C.vertexKey ((ids C).get i) == C.vertexKey x

private theorem numbered (L : Labels fs s C.ribbon.length C) :
    Function.Bijective (fun i => L.tail ((ids C).get i)) := by
  constructor
  · intro i j eq
    have keys := (L.same ((ids C).get i) ((ids C).get j)).mpr eq
    have nd := BoundaryState.keys_nodup (fun x : Fin C.ribbon.length => (C.vertexKey x).val)
      (List.finRange _)
    apply Fin.ext
    apply (nd.getElem_inj_iff (hi := by simpa [ids] using i.isLt)
      (hj := by simpa [ids] using j.isLt)).mp
    rw [List.getElem_map,List.getElem_map]
    exact congrArg Fin.val keys
  · intro v
    obtain ⟨d,hd⟩ := L.onto v
    let key := fun j : Fin C.ribbon.length => (C.vertexKey j).val
    have occ : key d ∈ (ids C).map key :=
      (BoundaryState.keys_mem ..).mpr (List.mem_map.mpr ⟨d,List.mem_finRange _,rfl⟩)
    obtain ⟨z,m,h⟩ := List.mem_map.mp occ
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact ⟨i,((L.same _ _).mp (Fin.ext h)).trans hd⟩

theorem address_spec (L : Labels fs s C.ribbon.length C)
    {E : Fin (ids C).length ≃ Nodes fs s}
    (lab : ∀ i, E i = L.tail ((ids C).get i)) (x : Fin C.ribbon.length) :
    address C x = some (E.symm (L.tail x)) := by
  unfold address
  cases h : (List.finRange (ids C).length).find?
      (fun i => C.vertexKey ((ids C).get i) == C.vertexKey x) with
  | none =>
    apply False.elim
    apply List.find?_eq_none.mp h _ (List.mem_finRange (E.symm (L.tail x)))
    exact beq_iff_eq.mpr ((L.same _ _).mpr (by rw [←lab,E.apply_symm_apply]))
  | some i =>
    apply congrArg some
    apply E.injective
    rw [E.apply_symm_apply,lab]
    have hit := List.find?_some h
    exact (L.same _ _).mp (beq_iff_eq.mp hit)

private theorem centre_point (s : Inventory) (a b : Node P) :
    oriented (role s a).val (role s b).val = true ↔
      ∃ p e, a = .centre p ∧ b = .point e := by
  cases a <;> cases b <;> simp [oriented,role] <;> split <;> simp

private theorem strand_spec (L : Labels fs s C.ribbon.length C)
    {E : Fin (ids C).length ≃ Nodes fs s}
    (lab : ∀ i, E i = L.tail ((ids C).get i)) (i j : Fin (ids C).length) :
    strand C i j = true ↔ ShadowRoutes.link E i j := by
  have mark (u) : tag C ((ids C).get u) = (role s (E u).val).val := by
    simp [tag,lab,(L.marks _).1]
  simp only [strand,host,Bool.and_eq_true,Bool.or_eq_true,L.links,mark,←lab,centre_point]
  constructor
  · rintro ⟨edge,⟨p,e,ci,pj⟩ | ⟨p,e,cj,pi⟩⟩
    · unfold ShadowRoutes.link
      rw [ci,pj]
      exact .toPoint ((spoke _ _ ci pj).mp edge)
    · unfold ShadowRoutes.link
      rw [pi,cj]
      exact .toCentre ((spoke _ _ cj pi).mp edge.symm)
  · intro h
    unfold ShadowRoutes.link at h
    generalize ci : (E i).val = a at h
    generalize cj : (E j).val = b at h
    cases h with
    | toPoint m => exact ⟨(spoke _ _ ci cj).mpr m, Or.inl ⟨_,_,rfl,rfl⟩⟩
    | toCentre m => exact ⟨((spoke _ _ cj ci).mpr m).symm, Or.inr ⟨_,_,rfl,rfl⟩⟩

theorem number (L : Labels fs s C.ribbon.length C) :
    ∃ E : Fin (ids C).length ≃ Nodes fs s, (∀ i, E i = L.tail ((ids C).get i)) ∧
      host C = ShadowRoutes.host fs s E ∧
      (∀ i j, strand C i j = true ↔ ShadowRoutes.link E i j) := by
  let E := Equiv.ofBijective _ (numbered L)
  have lab (i) : E i = L.tail ((ids C).get i) := rfl
  refine ⟨E,lab,?_,strand_spec L lab⟩
  unfold host ShadowRoutes.host
  congr 1
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [L.links,lab]

end Recognition.DirectSites
