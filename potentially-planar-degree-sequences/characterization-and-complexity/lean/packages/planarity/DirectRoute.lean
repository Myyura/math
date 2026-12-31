import DirectPin
import DirectPieces
import ElementaryCompare

/-! Each located site of the decoded record denotes the corresponding
vertex or midpoint of the actual prefix. We keep the orientation of the
two side slots in the core representation. Consequently each site can
support two slots and one spoke component. -/
namespace Recognition.DirectRoute
open PlanarDegrees.Frontier PlanarDegrees.FrontierStep Overlay OverlayMinor
open OverlayRead OverlayCoverage QuotientDP BoundaryState Finset BlockRouting
open DirectSites MarkedPlane

private abbrev Base (d : State n) := Fin (StateIncidence.names d).length
private def item (d : State n) (i : Base d) := (StateIncidence.names d).get i

private def atSite (p : Equiv.Perm (Fin n)) (a : Nodes fs s) : StateIncidence.Item n → Prop
  | .inl x => a.val = .vertex (p x).val
  | .inr q => ∃ e, a.val = .point e ∧ ends e (p q.1).val (p q.2).val

private theorem locations {t d : State n} (M : Model fs s t)
    (N : Naming fs s n C L) (iso : Iso N.perm d t)
    {E : Fin (ids C).length ≃ Nodes fs s} (lab : ∀ i, E i = L.tail ((ids C).get i))
    (i : Base d) : ∃ x, DirectPin.locate C (item d i) = some x ∧ atSite N.perm (E x) (item d i) := by
  have selected : StateIncidence.present d (item d i) = true :=
    (StateIncidence.names_mem d _).mp (List.get_mem ..)
  cases eq : item d i with
  | inl x =>
    have hx : StateIncidence.hasVertex t (N.perm x) = true :=
      (StateIncidence.hasVertex_map iso x).trans (by rw [eq] at selected; exact selected)
    exact DirectPin.vertex N lab x (ShadowRoutes.site_vertex M _ hx)
  | inr q =>
    have hq : StateIncidence.hasSide t (edgeMap N.perm q) = true :=
      (StateIncidence.hasSide_map iso q).trans (by rw [eq] at selected; exact selected)
    obtain ⟨u,e,hu,pt,ep⟩ := DirectPin.side N lab q (ShadowRoutes.site_side M _ hq)
    exact ⟨u,hu,e,pt,ep⟩

private def orientation (p : Equiv.Perm (Fin n)) (a : StateIncidence.Item n) : Bool :=
  match a with
  | .inl _ => false
  | .inr q => decide ((p q.1).val < (p q.2).val)

private theorem unique_site {p : Equiv.Perm (Fin n)} {a : Nodes fs s}
    {i j : StateIncidence.Item n} (u : atSite p a i) (v : atSite p a j)
    (same : orientation p i = orientation p j) : i = j := by
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      exact congrArg Sum.inl (p.injective (Fin.ext (Overlay.Node.vertex.inj (Eq.trans (Eq.symm u) v))))
    | inr q =>
      obtain ⟨e,he,_⟩ := v
      have ne := Eq.trans (Eq.symm u) he
      contradiction
  | inr q =>
    obtain ⟨e,he,up⟩ := u
    cases j with
    | inl y =>
      have ne := Eq.trans he.symm v
      contradiction
    | inr r =>
      obtain ⟨f,hf,vp⟩ := v
      obtain rfl := Overlay.Node.point.inj (he.symm.trans hf)
      simp only [orientation,decide_eq_decide] at same
      have ord := e.increasing
      apply congrArg Sum.inr
      apply Prod.ext <;> apply p.injective <;> apply Fin.ext <;>
        rcases up with ⟨l,h⟩|⟨l,h⟩ <;> rcases vp with ⟨l',h'⟩|⟨l',h'⟩ <;> omega

private theorem direction {d : State n} {p : Equiv.Perm (Fin n)}
    {a b : Nodes fs s} {i j : Base d} (u : atSite p a (item d i)) (v : atSite p b (item d j))
    (edge : SparseCompare.arc (StateIncidence.graph d) (.inl i) (.inl j)=true) :
    (shadow fs s).Adj a b := by
  have small (q : Side n) : 2*(d.pending q).toNat+(d.sealed q).toNat<4 := by
    cases d.pending q <;> cases d.sealed q <;> decide
  change (!(SparseCompare.low _ i && SparseCompare.low _ j) && StateIncidence.arc d (item d i) (item d j))=true at edge
  unfold SparseCompare.low at edge
  change (!(decide (StateIncidence.tint d (item d i)<4) && decide (StateIncidence.tint d (item d j)<4)) && _)=true at edge
  cases hi : item d i with
  | inl x =>
    cases hj : item d j with
    | inl y => simp [hi,hj,StateIncidence.arc] at edge
    | inr q =>
      rw [hi] at u
      rw [hj] at v
      obtain ⟨e,pt,ep⟩ := v
      apply (OverlayRead.primal a b (v := (p x).val) u pt).mpr
      simp [hi,hj,StateIncidence.arc,StateIncidence.tint] at edge
      rcases ep with ⟨l,r⟩|⟨l,r⟩ <;> simp [touches,edge,l]
  | inr q =>
    cases hj : item d j with
    | inl x =>
      rw [hi] at u
      rw [hj] at v
      obtain ⟨e,pt,ep⟩ := u
      apply (shadow fs s).adj_symm
      apply (OverlayRead.primal b a (v := (p x).val) v pt).mpr
      simp [hi,hj,StateIncidence.arc,StateIncidence.tint] at edge
      rcases ep with ⟨l,r⟩|⟨l,r⟩ <;> simp [touches,←edge,r]
    | inr z => simp [hi,hj,StateIncidence.tint,small] at edge

/-- Read the actual sites and their spoke components. No isomorphism
or permanent name has to be found by the algorithm. -/
theorem decoded {t d : State n} (M : Model fs s t) (ok : replay (fs.flatMap Face.sides) = some s)
    (N : Naming fs s n C L) (iso : Iso N.perm d t)
    {E : Fin (ids C).length ≃ Nodes fs s} (lab : ∀ i, E i = L.tail ((ids C).get i))
    (eq : host C = ShadowRoutes.host fs s E)
    (hl : ∀ i j, strand C i j = true ↔ ShadowRoutes.link E i j) :
    ∃ R : MinorWidth.Model (ElementaryCompare.pattern d) (host C) 3,
      R.pieces = DirectPieces.pieces (StateIncidence.graph d)
        (fun i => DirectPin.locate C ((StateIncidence.names d).get i)) (strand C) := by
  classical
  choose site found tracks using locations M N iso lab
  let enabled (i : Base d) := ∃ q, item d i = .inr q ∧ d.pending q = true
  suffices routes : ∃ P : Routes (StateIncidence.graph d) (host C) 2,
      P.site = site ∧ P.link = ShadowRoutes.link E by
    obtain ⟨P,h,k⟩ := routes
    exact DirectPieces.model P (fun i => by rw [h]; exact found i)
      (fun i j => by rw [k]; exact hl i j)
  refine ⟨⟨site,enabled,ShadowRoutes.link E,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro x y h
    change ShadowRoutes.Strand _ (E x).val (E y).val at h
    change ShadowRoutes.Strand _ (E y).val (E x).val
    generalize (E x).val = a at h ⊢
    generalize (E y).val = b at h ⊢
    cases h with
    | toCentre h => exact .toPoint h
    | toPoint h => exact .toCentre h
  · intro x y edge
    left
    rw [eq]
    change decide ((shadow fs s).Adj (E x) (E y))=true
    apply decide_eq_true
    change ShadowRoutes.Strand _ (E x).val (E y).val at edge
    generalize hx : (E x).val=a at edge
    generalize hy : (E y).val=b at edge
    cases edge with
    | toCentre m => exact (shadow fs s).adj_symm ((OverlayRead.spoke _ _ hy hx).mpr m)
    | toPoint m => exact (OverlayRead.spoke _ _ hx hy).mpr m
  · intro i j edge
    right; left
    rw [eq]
    change decide ((shadow fs s).Adj (E (site i)) (E (site j)))=true
    exact decide_eq_true (direction (tracks i) (tracks j) edge)
  · intro i j
    rw [SparseCompare.state_row]
    change (∃ p q,item d i=.inr p ∧ item d j=.inr q ∧ d.blocks p q=true) ↔ _
    have classify {p q} (ip : item d i=.inr p) (jq : item d j=.inr q) :
        d.blocks p q=true ↔ d.pending p=true ∧ d.pending q=true ∧
          Walk (ShadowRoutes.link E) (site i) (site j) := by
      have a := tracks i
      have b := tracks j
      rw [ip] at a
      rw [jq] at b
      obtain ⟨e,pt,rp⟩ := a
      obtain ⟨f,qt,rq⟩ := b
      rw [←iso.blocks,←iso.pending,←iso.pending q]
      exact ShadowRoutes.same_at M ok E (p := edgeMap N.perm p) (q := edgeMap N.perm q) rp rq pt qt
    constructor
    · rintro ⟨p,q,ip,jq,yes⟩
      obtain ⟨a,b,w⟩ := (classify ip jq).mp yes
      exact ⟨⟨p,ip,a⟩,⟨q,jq,b⟩,w⟩
    · rintro ⟨⟨p,ip,a⟩,⟨q,jq,b⟩,w⟩
      exact ⟨p,q,ip,jq,(classify ip jq).mpr ⟨a,b,w⟩⟩
  · intro x
    have bound : (univ.filter (fun i => site i=x)).card ≤ (univ : Finset Bool).card := by
      apply card_le_card_of_injOn (fun i => orientation N.perm (item d i)) (fun _ _ => mem_univ _)
      intro i hi j hj o
      have inj : Function.Injective (item d) :=
        List.nodup_iff_injective_get.mp (StateIncidence.names_nd d)
      have same := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have a := tracks i
      rw [same] at a
      exact inj (unique_site a (tracks j) o)
    simpa using bound

end Recognition.DirectRoute
