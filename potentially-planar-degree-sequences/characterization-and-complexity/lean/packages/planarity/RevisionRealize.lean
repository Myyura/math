import RevisionTower

/-! Reading the degrees in table order and transferring the labelled mesh
to a sphere model. -/
namespace Recognition.RevisionConstruction.Tower
open Reduction RevisionBase Plan SourceMap SourceBridge Layers
variable {I : Instance} {P : Plan I} (T : Tower P)

private theorem lookup (h : Valid I) (v : Nat) (hv : v < s I) :
    (q I)[v]? =
      if v < startA I then (core I.bins)[v]? else
      if v < startY I then some 4 else
      if v < startX2 I then some 3 else
      if v < startI I then some 4 else
      if v < startR I then (I.weights[v-startI I]?).map (fun w => 5+4*w) else
      some (12+4*I.capacity) := by
  have e : startY I = 4*I.bins + 3 + (3*I.bins + 2*mass I) := by
    unfold startY startX1 startX0 startA; omega
  have f : startI I = startX2 I + 2*mass I := by unfold startI startX3; omega
  have g : s I = startR I + I.bins := by
    unfold s startR startI startX3 startX2 startY startX1 startX0 startA; omega
  simp only [q,List.getElem?_append,List.length_append,List.length_map,List.length_replicate,
    core_length,h.2.1,List.getElem?_replicate,List.getElem?_map, ← e,
    ← show startX2 I = startY I + 3*I.bins by rfl, ← f,
    ← show startR I = startI I + 3*I.bins by rfl]
  unfold startA startR startX2 at *
  split_ifs <;> first | rfl | omega

theorem value (hb : P.balanced) (v : Nat) (hv : v < s I) :
    (q I)[v]? = some (T.final.neighbors v).length := by
  rw [lookup P.valid _ hv]
  have pos := positions (I := I)
  have xdeg (h : (startX0 I ≤ v ∧ v < startY I) ∨ (startX2 I ≤ v ∧ v < startI I)) :
      (T.final.neighbors v).length = 4 := by
    obtain ⟨i,hi⟩ := (P.tail_range v).mpr (by omega)
    rcases (P.mem_tail _ _).mp hi with ⟨j,t,rfl⟩ | rfl
    · exact (T.final_path i).2 j t
    · have := cap_bounds i; omega
  split
  · exact T.final_core _ ‹_›
  split
  · by_cases a : v < startX0 I
    · obtain ⟨i,rfl⟩ := (P.a_range v).mpr (by omega)
      rw [T.final_a]
    · rw [xdeg (by omega)]
  split
  · obtain ⟨i,rfl⟩ := (cap_range I v).mpr (by omega)
    rw [(T.final_path i).1]
  split
  · rw [xdeg (by omega)]
  split
  · obtain ⟨i,rfl⟩ := (P.item_range v).mpr (by omega)
    rw [T.final_item]
    simp [item, weight]
  · obtain ⟨r,rfl⟩ := (root_range I v).mpr (by omega)
    rw [T.final_root,hb r]

noncomputable def model (hb : P.balanced) (B : Bridge T.final) : Model (q I) where
  V := B.V
  map := B.map
  vertices := B.enum
  label := B.label
  inj _ _ h := B.inj h
  hits i := by rw [q_length I P.valid, ← T.vertices, B.hits]
  value a := by
    have bound := (T.vertices _).mp ((B.hits _).mpr ⟨a,rfl⟩)
    rw [B.degree_eq (regular T.fourth.stacked), T.value hb _ bound]
    rfl

theorem lift_edge (hb : P.balanced) (B : Bridge T.final) {x y : Nat}
    (hx : x < s I) (hy : y < s I)
    (h : x ∈ T.final.neighbors y ∨ y ∈ T.final.neighbors x) :
    (T.model hb B).edge x y := by
  obtain ⟨a,rfl⟩ := (B.hits _).mp ((T.vertices _).mpr hx)
  obtain ⟨b,rfl⟩ := (B.hits _).mp ((T.vertices _).mpr hy)
  refine ⟨a,b,rfl,rfl,?_⟩
  rcases h with h|h
  · obtain ⟨c,hc⟩ := (B.edge b a).mpr h
    exact ⟨c,B.map.flip hc⟩
  · exact (B.edge a b).mpr h

end Recognition.RevisionConstruction.Tower
