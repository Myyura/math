import RevisionDegrees
import RevisionPaths

/-! The fourth batch continues each start with its entire strip and cap.
Only the degrees of the roots depend on how the triples were chosen. -/
namespace Recognition.RevisionConstruction
open Reduction RevisionBase Plan SourceMap SourceBridge
variable {I : Instance} {P : Plan I}

structure Tower (P : Plan I) extends Frame P where
  final : Mesh
  fourth : Batch starts final (pathFace P) P.tail Finset.univ

theorem tower (P : Plan I) : Nonempty (Tower P) := by
  obtain ⟨F⟩ := frame P
  obtain ⟨N,b⟩ := batch F.starts F.third.stacked (pathFace P) P.tail F.path_face
    (fun _ _ e => P.a_inj (congrArg Face.c e))
    (fun i x h => by rw [F.starts_mem]; have := P.tail_bounds h; omega)
    P.nodup_tail P.tail_disjoint Finset.univ
  exact ⟨F,N,b⟩

namespace Tower
variable (T : Tower P)

theorem vertices (v : Nat) : T.final.vertex v ↔ v < s I := by
  have := positions (I := I)
  rw [T.fourth.vertices,T.starts_mem]
  simp only [Finset.mem_univ,true_and,P.tail_range]
  omega

theorem final_core (v : Nat) (h : v < startA I) :
    (core I.bins)[v]? = some (T.final.neighbors v).length := by
  have pos := positions (I := I)
  have z (i : Place I) : increment (pathFace P i) (P.tail i) v = 0 := by
    have := P.a_bounds i
    have := P.item_bounds i
    have := root_bounds i.1
    simp [increment,pathFace, show v ≠ P.a i by omega, show v ≠ P.item i by omega,
      show v ≠ root i.1 by omega]
  rw [T.fourth.degree _ ((T.starts_mem _).mpr (by omega)),T.starts_core _ h]
  simp [z]

theorem final_root (r : Fin I.bins) :
    (T.final.neighbors (root r)).length = 12 + 4*P.total r := by
  have pos := positions (I := I)
  have hr := root_bounds r
  have z (i : Place I) : increment (pathFace P i) (P.tail i) (root r) =
      if r = i.1 then 4*P.weight i + 1 else 0 := by
    have := P.a_bounds i
    have := P.item_bounds i
    simp [increment,pathFace, show root r ≠ P.a i by omega, show root r ≠ P.item i by omega,
      root_inj.eq_iff,P.tail_len]
  rw [T.fourth.degree _ ((T.starts_mem _).mpr (by omega)),T.starts_root,
    Fintype.sum_prod_type]
  simp only [z,Fin.sum_univ_three,Finset.sum_add_distrib,total]
  simp; omega

theorem final_item (i : Place I) :
    (T.final.neighbors (P.item i)).length = 5 + 4*P.weight i := by
  have pos := positions (I := I)
  have hi := P.item_bounds i
  have z (j : Place I) : increment (pathFace P j) (P.tail j) (P.item i) =
      if i = j then 4*P.weight j + 1 else 0 := by
    have := P.a_bounds j
    have := root_bounds j.1
    simp [increment,pathFace,show P.item i ≠ P.a j by omega, show P.item i ≠ root j.1 by omega,
      P.item_inj.eq_iff,P.tail_len]
  rw [T.fourth.degree _ ((T.starts_mem _).mpr (by omega)),T.starts_item]
  simp [z]; omega

theorem final_a (i : Place I) : (T.final.neighbors (P.a i)).length = 4 := by
  have pos := positions (I := I)
  have hi := P.a_bounds i
  have z (j : Place I) : increment (pathFace P j) (P.tail j) (P.a i) =
      if i = j then 1 else 0 := by
    have := P.item_bounds j
    have := root_bounds j.1
    have ne : P.tail j ≠ [] := by intro e; have := P.tail_len j; rw [e] at this; simp at this
    simp [increment,pathFace,show P.a i ≠ P.item j by omega,show P.a i ≠ root j.1 by omega,
      P.a_inj.eq_iff,ne]
  rw [T.fourth.degree _ ((T.starts_mem _).mpr (by omega)),T.third.three]
  simp [z]

theorem final_path (i : Place I) :
    (T.final.neighbors (cap i)).length = 3 ∧
    ∀ j t, (T.final.neighbors (P.x t ⟨i,j⟩)).length = 4 := by
  obtain ⟨M,hM⟩ := T.fourth.born i (Finset.mem_univ _)
  have pos := positions (I := I)
  have good (x) (hx : x ∈ P.tail i) :
      x ≠ (pathFace P i).a ∧ x ≠ (pathFace P i).b := by
    have := P.item_bounds i
    have := root_bounds i.1
    have := P.tail_bounds hx
    simp only [pathFace]; omega
  have ne := chain_new_degree M (pathFace P i) (P.strip i _ le_rfl) (cap i) (P.nodup_tail i) good
  constructor
  · rw [hM _ ((P.mem_tail _ _).mpr (.inr rfl))]
    exact ne.1
  · intro j t
    rw [hM _ ((P.mem_tail _ _).mpr (.inl ⟨j,t,rfl⟩))]
    exact ne.2 _ ((P.mem_strip _ _ _ _).mpr ⟨j,j.isLt,t,rfl⟩)

theorem poles (i : Place I) {v} (hv : v ∈ P.tail i) :
    root i.1 ∈ T.final.neighbors v ∧ P.item i ∈ T.final.neighbors v := by
  obtain ⟨M,hM⟩ := T.fourth.born i (Finset.mem_univ _)
  rw [hM _ hv]
  exact chain_poles _ _ _ (P.nodup_tail i) hv

private theorem pair {x y : Nat} {l : List Nat} (h : Consecutive x y l) : y ∈ l := by
  induction h with
  | here => simp
  | later _ _ ih => simp [ih]

private theorem after (M : Mesh) (f : Face) (l : List Nat) (nd : l.Nodup) {x y : Nat}
    (h : Consecutive x y (f.c :: l)) : y ∈ l ∧ x ∈ (chain M f l).neighbors y := by
  cases h with
  | later h _ => exact ⟨pair h,chain_path M f h nd⟩
  | here t =>
    refine ⟨by simp,?_⟩
    apply chain_keep_edge _ _ _ _ _ (List.nodup_cons.mp nd).1
    simp [stack]

theorem step (i : Place I) {x y : Nat} (h : Consecutive x y (P.a i :: P.tail i)) :
    x ∈ T.final.neighbors y := by
  obtain ⟨M,hM⟩ := T.fourth.born i (Finset.mem_univ _)
  have e := after M (pathFace P i) (P.tail i) (P.nodup_tail i) h
  rw [hM _ e.1]
  exact e.2

end Tower
end Recognition.RevisionConstruction
