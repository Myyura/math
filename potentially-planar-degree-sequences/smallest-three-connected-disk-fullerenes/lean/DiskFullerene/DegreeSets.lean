import DiskFullerene.Main
import DiskFullerene.Deletion
import DiskFullerene.HexMatching

/-! The vertices below are the faces of the input map. In particular a
subgraph certificate carries a concrete spherical host, not a planarity
hypothesis about a new list of edges. -/
namespace DiskFullerene
open Construction Dual CanonicalIso

namespace CanonicalIso.Labeling
variable {M : MapData} {n : Nat} {G : IsDiskFullerene M (n+12)}
  (L : Labeling G) (six : M.hexagons = 6)
include six in
theorem degree_label (x) (hx : x ∈ vertices n) :
    (dualRow G (L.label x)).length = degree n x := by
  let ns := ((vertices n).filter (adj n x)).map L.label
  have hn : ns.Nodup := List.pairwise_map.mpr
    (((vertices_nodup n).filter (adj n x)).imp_of_mem
      (fun ha hb ne eq => ne (L.inject _ (List.mem_filter.mp ha).1 _
        (List.mem_filter.mp hb).1 eq)))
  have perm : ns.Perm (dualRow G (L.label x)) := by
    apply (List.perm_ext_iff_of_nodup hn
      (row_nodup G (noRepeatOnSphere G (by omega)) _)).mpr
    intro f
    constructor
    · intro hf
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
      have ⟨mem,e⟩ := List.mem_filter.mp hy
      exact L.contains _ hx _ mem e
    · intro hf
      obtain ⟨y,hy,ey⟩ := List.mem_map.mp ((L.surjective six).mem_iff.mpr
        (List.mem_finRange f))
      subst f
      exact List.mem_map.mpr ⟨y,List.mem_filter.mpr
        ⟨hy,(L.full_edges six _ _ hx hy).mpr hf⟩,rfl⟩
  rw [← perm.length_eq]
  simp [ns,degree,List.countP_eq_length_filter]

include six L in
theorem inverse_labels :
    ∃ inv : Face M → Vertex,
      (∀ f, inv f ∈ vertices n ∧ L.label (inv f) = f) ∧
      ∀ v ∈ vertices n, inv (L.label v) = v := by
  have ex (f : Face M) : ∃ v ∈ vertices n, L.label v = f :=
    List.mem_map.mp ((L.surjective six).mem_iff.mpr (List.mem_finRange f))
  exact ⟨fun f => (ex f).choose, fun f => (ex f).choose_spec,
    fun v hv => L.inject _ (ex (L.label v)).choose_spec.1 _ hv
      (ex (L.label v)).choose_spec.2⟩
end CanonicalIso.Labeling

/-- A perfect matching in the graph induced by all degree-six vertices
of the spherical dual. Its values away from those vertices are irrelevant. -/
def HexagonMatching {M h} (G : IsDiskFullerene M h) : Prop :=
  ∃ p : Face M → Face M, ∀ f, (dualRow G f).length = 6 →
    (dualRow G (p f)).length = 6 ∧ p f ≠ f ∧ p (p f) = f ∧ p f ∈ dualRow G f

/-- The connected simple subgraph on all faces has a triangle, one vertex of degree m
and all other vertices of degree five. Planarity is witnessed by containment
in the face adjacency graph of G. -/
def TwoDegrees {M h} (G : IsDiskFullerene M h) (m N : Nat) : Prop :=
  M.faces.length = N ∧
  ∃ (e : Face M → Face M → Bool) (w : Face M),
    (∀ x y, e x y = e y x) ∧ (∀ x, e x x = false) ∧
    (∀ x y, e x y = true → y ∈ dualRow G x) ∧
    (∀ x y, Separation.Walk (fun u v => e u v = true) x y) ∧
    (∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ e x y = true ∧ e y z = true ∧ e z x = true) ∧
    (List.finRange M.faces.length).countP (e w) = m ∧
    ∀ x, x ≠ w → (List.finRange M.faces.length).countP (e x) = 5

/-- Transport the matching criterion along a labeling extracted from
an arbitrary equality map. The strip length is not bounded. -/
theorem hexagon_matching_iff {M h} (G : IsDiskFullerene M h) (hh : 12 ≤ h)
    (six : M.hexagons = 6) : HexagonMatching G ↔ h = 12 ∨ h = 13 := by
  obtain ⟨n,rfl⟩ : ∃ n, h = n + 12 := ⟨h-12, by omega⟩
  obtain ⟨L⟩ := equality_labeling G six
  obtain ⟨inv,right,left⟩ := L.inverse_labels six
  have deg (f) : (dualRow G f).length = degree n (inv f) := by
    have e := L.degree_label six _ (right f).1
    rwa [(right f).2] at e
  have eq : HexagonMatching G ↔ HexMatching n := by
    constructor
    · rintro ⟨p,hp⟩
      refine ⟨fun v => inv (p (L.label v)), ?_⟩
      intro v hv dv
      have d := (L.degree_label six _ hv).trans dv
      obtain ⟨d',ne,twice,edge⟩ := hp _ d
      refine ⟨(right _).1, (deg _).symm.trans d', ?_, ?_, ?_⟩
      · intro e
        exact ne ((right _).2.symm.trans (congrArg L.label e))
      · dsimp only
        rw [(right _).2,twice,left v hv]
      · apply (L.full_edges six _ _ hv (right _).1).mpr
        rwa [(right _).2]
    · rintro ⟨p,hp⟩
      refine ⟨fun f => L.label (p (inv f)), ?_⟩
      intro f df
      obtain ⟨mem,d',ne,twice,edge⟩ := hp _ (right f).1 ((deg f).symm.trans df)
      refine ⟨(L.degree_label six _ mem).trans d', ?_, ?_, ?_⟩
      · intro e
        exact ne (L.inject _ mem _ (right f).1 (e.trans (right f).2.symm))
      · dsimp only
        rw [left _ mem,twice,(right _).2]
      · have a := L.contains _ (right f).1 _ mem edge
        rwa [(right _).2] at a
  rw [eq,hexMatching_iff]
  omega

/-- The new graphs are spanning subgraphs of actual spherical duals.
The same construction works with any labeling of an equality map. -/
theorem degree_set_subgraph {m : Nat} (hm : 12 ≤ m) {M}
    (G : IsDiskFullerene M (deletionIndex m + 12)) (six : M.hexagons = 6) :
    TwoDegrees G m (if m ≤ 13 then m+13 else m+15) := by
  let n := deletionIndex m
  obtain ⟨L⟩ := equality_labeling G six
  obtain ⟨inv,right,left⟩ := L.inverse_labels six
  let e := fun f g => subAdj n (inv f) (inv g)
  have num (f) : (List.finRange M.faces.length).countP (e f) = subDegree n (inv f) := by
    rw [← (L.surjective six).countP_eq (e f),List.countP_map]
    apply List.countP_congr
    intro x hx
    simp only [Function.comp_apply,e,left x hx]
  have hp : Vertex.pole ∈ vertices n := by simp [vertices]
  obtain ⟨size,pole,other⟩ := deletion_spec hm
  have order := (L.surjective six).length_eq
  simp only [List.length_map,List.length_finRange] at order
  refine ⟨order.symm.trans size,e,L.label .pole,fun x y => subAdj_symm _ _ _,
    fun x => subAdj_loopless _ _,?_,?_,?_,?_,?_⟩
  · intro x y edge
    have e' := L.contains _ (right x).1 _ (right y).1 (subAdj_sub edge)
    rwa [(right x).2,(right y).2] at e'
  · intro x y
    have lift {u v} (p : Separation.Walk (subEdge n) u v) :
        Separation.Walk (fun a b => e a b = true) (L.label u) (L.label v) := by
      induction p with
      | refl => exact .refl
      | step _ edge ih =>
        obtain ⟨ha,hb,ab⟩ := edge
        exact ih.step (by simp only [e,left _ ha,left _ hb,ab])
    have p := lift (deletion_connected n (inv x) (inv y) (right x).1 (right y).1)
    rwa [(right x).2,(right y).2] at p
  · let v (i : Fin 10) := Vertex.cap false i
    have mem (i) : v i ∈ vertices n := by simp [v,vertices]
    have inj (i j) (h : i ≠ j) : L.label (v i) ≠ L.label (v j) := by
      intro bad
      have eq := L.inject _ (mem i) _ (mem j) bad
      exact h (Vertex.cap.inj eq).2
    refine ⟨L.label (v 0),L.label (v 1),L.label (v 2),inj _ _ (by decide),
      inj _ _ (by decide),inj _ _ (by decide),?_⟩
    simp only [e,left _ (mem _)]
    exact sub_triangle n
  · rw [num,left _ hp]
    exact pole
  · intro x hx
    rw [num]
    exact other _ (right x).1 (fun he => hx ((right x).2.symm.trans (congrArg L.label he)))

/-- Existence, including the spherical host, connectivity and a triangle in the subgraph. -/
theorem degree_set_examples {m : Nat} (hm : 12 ≤ m) :
    ∃ (M : MapData) (G : IsDiskFullerene M (if m ≤ 13 then m else m+2)),
      M.hexagons = 6 ∧ TwoDegrees G m (if m ≤ 13 then m+13 else m+15) := by
  have h : (if m ≤ 13 then m else m+2) = deletionIndex m + 12 := by
    unfold deletionIndex
    split <;> omega
  rw [h]
  obtain ⟨M,G,six,_⟩ := PrimalSplice.upperBound (deletionIndex m+12) (by omega)
  exact ⟨M,G,six,degree_set_subgraph hm G six⟩

end DiskFullerene
