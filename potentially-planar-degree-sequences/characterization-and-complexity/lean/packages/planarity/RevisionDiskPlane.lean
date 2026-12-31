import RevisionDiskConnect
import RowSphere

/-! The graph of the glued face list, with one vertex per occupied
label, and its sphere rotation via RowSphere.list_plane. -/
namespace Recognition.RevisionDisk.Cycle
open V RowPageDisks LeanPool.K5MinorFreeChoosability
variable {b : ℕ} [NeZero b]

def ledger (x y : Bits b) := (sphere x y).bind side
def names (x y : Bits b) := (ledger x y).map Prod.fst
def verts (x y : Bits b) := (names x y).toFinset

def graph (hb : 5 ≤ b) (x y : Bits b) : SimpleGraph (verts x y) where
  Adj u v := (u.val,v.val) ∈ ledger x y
  symm := ⟨fun _ _ h => sphere_twin x y h⟩
  loopless := ⟨fun _ h => sphere_ne hb x y h rfl⟩

theorem ledger_nd (hb : 5 ≤ b) (x y : Bits b) : (ledger x y).Nodup := by
  rw [ledger,sphere_darts]; exact whole_nd hb x y

theorem labels (x y : Bits b) {e : U b × U b} (he : e ∈ ledger x y) :
    e.1 ∈ verts x y ∧ e.2 ∈ verts x y :=
  ⟨Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨e,he,rfl⟩),
   Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨e.swap,sphere_twin x y he,rfl⟩)⟩

theorem graph_degree (hb : 5 ≤ b) (x y : Bits b) (u : verts x y) :
    Nat.card {v // (graph hb x y).Adj u v} = (names x y).count u.val := by
  classical
  let S := (ledger x y).toFinset.filter (fun e => u.val = e.1)
  have mem (e) : e ∈ S ↔ e ∈ ledger x y ∧ u.val = e.1 := by simp [S]
  let E : {v // (graph hb x y).Adj u v} ≃ ↥S := {
    toFun := fun v => ⟨(u.val,v.val.val),(mem _).mpr ⟨v.property,rfl⟩⟩
    invFun := fun e => ⟨⟨e.val.2,(labels x y ((mem _).mp e.property).1).2⟩,by
      change (u.val,e.val.2) ∈ ledger x y
      rw [((mem _).mp e.property).2]
      exact ((mem _).mp e.property).1⟩
    left_inv := fun _ => rfl
    right_inv := fun e => Subtype.ext (Prod.ext ((mem _).mp e.property).2 rfl) }
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe,names,Multiset.count_map]
  change S.val.card = _
  rw [show S.val = _ from Finset.filter_val _ _,Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (ledger_nd hb x y)]

theorem graph_planar (hb : 5 ≤ b) (x y : Bits b)
    (eu : (sphere x y).card + 4 = 2*(verts x y).card)
    (pos : 0 < (sphere x y).card) : IsPlanar (graph hb x y) := by
  classical
  let S := verts x y
  let n := S.card
  let e : ↥S ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let lab (v : U b) := if hv : v ∈ S then (e ⟨v,hv⟩).val else 0
  have labv (u : S) : lab u.val = (e u).val := by simp [lab,u.property]
  have inj {u v : U b} (hu : u ∈ S) (hv : v ∈ S) (eq : lab u = lab v) : u = v := by
    rw [show lab u = _ from labv ⟨u,hu⟩,show lab v = _ from labv ⟨v,hv⟩] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  let label (t : Tri (U b)) : Triangle := ⟨lab t.1, lab t.2.1, lab t.2.2⟩
  let rows := ((sphere x y).map label).toList
  have side_eq (t) : (↑(label t).sides : Multiset _) = (side t).map (pair lab) := by
    simp [label,Triangle.sides,side,pair]; rfl
  have darts_eq : (↑(RowSphere.darts rows) : Multiset _) = (ledger x y).map (pair lab) := by
    rw [RowSphere.darts,← Multiset.coe_bind]
    unfold rows
    rw [Multiset.coe_toList,Multiset.bind_map,ledger,Multiset.map_bind]
    simp only [side_eq]
  have mem (z) : z ∈ RowSphere.darts rows ↔ ∃ w ∈ ledger x y, pair lab w = z := by
    rw [←Multiset.mem_coe,darts_eq,Multiset.mem_map]
  have lengths : rows.length = (sphere x y).card := by
    rw [← Multiset.coe_card]; unfold rows; rw [Multiset.coe_toList,Multiset.card_map]
  have twin (z) (hz : z ∈ RowSphere.darts rows) : z.swap ∈ RowSphere.darts rows := by
    obtain ⟨w,hw,rfl⟩ := (mem _).mp hz
    exact (mem _).mpr ⟨_,sphere_twin _ _ hw,rfl⟩
  have nd : (RowSphere.darts rows).Nodup := by
    rw [← Multiset.coe_nodup,darts_eq,Multiset.nodup_map_iff_inj_on (ledger_nd hb x y)]
    intro u hu v hv eq
    exact Prod.ext (inj (labels _ _ hu).1 (labels _ _ hv).1 (Prod.mk.inj eq).1)
      (inj (labels _ _ hu).2 (labels _ _ hv).2 (Prod.mk.inj eq).2)
  have proper (z) (hz : z ∈ RowSphere.darts rows) : z.1 < n ∧ z.2 < n ∧ z.1 ≠ z.2 := by
    obtain ⟨w,hw,rfl⟩ := (mem _).mp hz
    obtain ⟨a,c⟩ := labels _ _ hw
    exact ⟨lt_of_eq_of_lt (labv ⟨_,a⟩) (e ⟨_,a⟩).isLt,lt_of_eq_of_lt (labv ⟨_,c⟩) (e ⟨_,c⟩).isLt,
      fun eq => sphere_ne hb x y hw (inj a c eq)⟩
  have used (i : Fin n) : ∃ j, (i.val,j) ∈ RowSphere.darts rows := by
    obtain ⟨u,rfl⟩ := e.surjective i
    have m : u.val ∈ names x y := Multiset.mem_toFinset.mp u.property
    obtain ⟨w,hw,eq⟩ := Multiset.mem_map.mp m
    exact ⟨_,(mem _).mpr ⟨_,hw,Prod.ext (congrArg lab eq |>.trans (labv u)) rfl⟩⟩
  have onrow (t) (ht : t ∈ sphere x y) : label t ∈ rows :=
    Multiset.mem_toList.mpr (Multiset.mem_map.mpr ⟨_,ht,rfl⟩)
  have linked (a) (ha : a ∈ rows) (c) (hc : c ∈ rows) :
      Relation.ReflTransGen (FaceStep rows) a c := by
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp ha)
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp hc)
    let P (z) := Relation.ReflTransGen (FaceStep rows) (label t) (label z)
    have hit (z) (w) (m : w ∈ side z) : pair lab w ∈ (label z).sides := by
      rw [←Multiset.mem_coe,side_eq]
      exact Multiset.mem_map.mpr ⟨_,m,rfl⟩
    have step (z) (hz : z ∈ sphere x y) (w) (hw : w ∈ sphere x y) (d)
        (hd : d ∈ side z) (hr : d.swap ∈ side w) : P z → P w :=
      fun reach => reach.tail ⟨onrow _ hz,onrow _ hw,_,_,hit _ _ hd,hit _ _ hr⟩
    have mono : MonoFaces (sphere x y) P :=
      fun z hz w hw d hd hr => ⟨step z hz w hw d hd hr,step w hw z hz d.swap hr hd⟩
    exact (sphere_uniform _ _ _ mono t ht u hu).mp .refl
  change (sphere x y).card + 4 = 2*n at eu
  have planar := RowSphere.list_plane n ((sphere x y).card-1) rows (by omega)
    proper twin nd used linked (by omega)
  apply isPlanar_of_iso planar
  refine ⟨e,?_⟩
  intro u v
  constructor
  · intro h
    have h' : ((e u).val,(e v).val) ∈ RowSphere.darts rows := h.2.elim id (twin _)
    obtain ⟨a,ha,eq⟩ := (mem _).mp h'
    have eq' : a = (u.val,v.val) := Prod.ext
      (inj (labels _ _ ha).1 u.property ((Prod.mk.inj eq).1.trans (labv u).symm))
      (inj (labels _ _ ha).2 v.property ((Prod.mk.inj eq).2.trans (labv v).symm))
    change (u.val,v.val) ∈ ledger x y
    exact eq' ▸ ha
  · intro h
    exact ⟨e.injective.ne h.ne, Or.inl ((mem _).mpr ⟨_,h,Prod.ext (labv u) (labv v)⟩)⟩

end Recognition.RevisionDisk.Cycle
