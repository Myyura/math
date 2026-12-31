import HalfBound.ExactMaximum
import HalfBound.ExactStripReplay
import SparseBoundary.Cut
import Mathlib.Data.List.Perm.Subperm

namespace HalfBound.Strict
open SparseBoundary SparseBoundary.Graph

set_option maxHeartbeats 1000000

private def hi (i : Fin 5) : Fin 10 := ⟨i.val, by omega⟩
private def top9 : List (Fin 10) := [0,1,2,3,4]
private def bot9 : List (Fin 10) := [5,6,7,8,9]
private def data9 : List ℕ := [6,6,6,6,6,3,3,3,3,2]

private theorem hi_inj {i j : Fin 5} (h : hi i = hi j) : i = j := by
  exact Fin.ext (congrArg (fun x : Fin 10 => x.val) h)
private theorem hi_mem : ∀ i, hi i ∈ top9 := by decide
private theorem sep : ∀ i, hi i ∉ bot9 := by decide

variable {G : Graph 10}

private theorem absent {v : Fin 10} {xs : List (Fin 10)} (nodup : xs.Nodup)
    (neg : ∀ w ∈ xs, w ∈ top9 ∧ G.adj v w = false) :
    G.neighboursIn v top9 + xs.length ≤ 5 := by
  have e := (List.filter_append_perm (G.adj v) top9).length_eq
  rw [List.length_append,show top9.length = 5 by rfl] at e
  have sub : xs ⊆ top9.filter (fun w => !G.adj v w) := by
    intro w hw
    exact List.mem_filter.mpr ⟨(neg w hw).1, by simp [(neg w hw).2]⟩
  exact Nat.le_trans (Nat.add_le_add_left (nodup.subperm sub).length_le _) (Nat.le_of_eq e)

private def small9 (G : Graph 10) (x : Fin 10) := decide (G.neighboursIn x top9 ≤ 2)

private theorem row_cap9 (xs : List (Fin 10)) (sub : xs ⊆ top9) :
    G.arcs xs top9 + 2 * (xs.filter (small9 G)).length ≤ 4 * xs.length := by
  induction xs with
  | nil => simp [arcs]
  | cons v vs ih =>
    have cap : G.neighboursIn v top9 + 1 ≤ 5 := by
      apply absent (xs:=[v]) (by simp)
      simp [sub (show v ∈ v::vs by simp)]
    have ih' := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    simp only [arcs,List.map_cons,List.sum_cons,List.filter_cons,List.length_cons] at ih' ⊢
    unfold small9 at *
    split <;> simp_all only [List.length_cons,decide_eq_true_eq] <;> omega

private theorem no_triangle9 (r : G.Realizes data9)
    {i j k : Fin 5} (d : i ≠ j) (e : i ≠ k) (f : j ≠ k)
    (a : G.adj (hi i) (hi j) = false) (b : G.adj (hi i) (hi k) = false)
    (c : G.adj (hi j) (hi k) = false) : False := by
  have cut : 30 ≤ 14 + G.arcs top9 top9 :=
    cut_lower_bound (high:=[6,6,6,6,6]) (low:=[3,3,3,3,2]) r
  have bound := row_cap9 (G:=G) top9 (by exact fun _ h => h)
  rw [show top9.length=5 by rfl] at bound
  let xs := [hi i,hi j,hi k]
  have nodup : xs.Nodup := by
    have h : Function.Injective hi := fun _ _ => hi_inj
    simp [xs,h.eq_iff,d,e,f]
  have sub : xs ⊆ top9.filter (small9 G) := by
    intro w hw
    have mem : ∀ v ∈ xs, v ∈ top9 := by
      intro v hv
      simp [xs] at hv
      rcases hv with rfl | rfl | rfl <;> exact hi_mem _
    refine List.mem_filter.mpr ⟨mem _ hw,decide_eq_true ?_⟩
    have empty : ∀ v ∈ xs, v ∈ top9 ∧ G.adj w v = false := by
      intro v hv
      refine ⟨mem _ hv,?_⟩
      simp [xs] at hv hw
      rcases hw with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact G.adj_self _ | assumption | (rwa [G.adj_comm])
    have cap := absent nodup empty
    rw [show xs.length=3 by rfl] at cap
    omega
  have h := (nodup.subperm sub).length_le
  rw [show xs.length=3 by rfl] at h
  omega

private theorem outside (r : G.Realizes data9)
    {i j : Fin 5} (d : i ≠ j) (a : G.adj (hi i) (hi j) = false) :
    3 ≤ (bot9.filter (G.adj (hi i))).length := by
  have cap := absent (G:=G) (v:=hi i) (xs:=[hi i,hi j])
    (by simp [show hi i ≠ hi j from fun h => d (hi_inj h)])
    (by simp [hi_mem,a])
  have six : G.degree (hi i) = 6 :=
    (r (hi i)).trans ((by decide : ∀ i : Fin 5, data9[hi i] = 6) i)
  unfold degree at six
  rw [show List.finRange 10=top9++bot9 by decide,List.filter_append,List.length_append] at six
  simp only [List.length_cons,List.length_nil,neighboursIn] at cap
  omega

private theorem meet9 (r : G.Realizes data9)
    {i j : Fin 5} (d : i ≠ j) (a : G.adj (hi i) (hi j) = false) :
    ∃ z ∈ bot9, G.adj z (hi i) = true ∧ G.adj z (hi j) = true := by
  have pi := outside r d a
  have pj := outside r (Ne.symm d) ((G.adj_comm _ _).trans a)
  by_contra no
  have sub : bot9.filter (G.adj (hi j)) ⊆ bot9.filter (fun w => !G.adj (hi i) w) := by
    intro z hz
    obtain ⟨m,ez⟩ := List.mem_filter.mp hz
    refine List.mem_filter.mpr ⟨m,?_⟩
    cases test : G.adj (hi i) z with
    | false => rfl
    | true =>
      exact False.elim (no ⟨z,m,(G.adj_comm _ _).trans test,(G.adj_comm _ _).trans ez⟩)
  have hd : bot9.Nodup := by decide
  have eq := (List.filter_append_perm (G.adj (hi i)) bot9).length_eq
  rw [List.length_append,show bot9.length=5 by rfl] at eq
  have filtered : (bot9.filter (G.adj (hi j))).Nodup := hd.filter _
  have := (filtered.subperm sub).length_le
  omega

private theorem few9 (r : G.Realizes data9) {z : Fin 10} (m : z ∈ bot9)
    {i j k : Fin 5} (d : i ≠ j) (e : i ≠ k) (f : j ≠ k)
    (a : G.adj z (hi i) = true) (b : G.adj z (hi j) = true)
    (c : G.adj z (hi k) = true)
    {l : Fin 5} (edge : G.adj z (hi l) = true) : l=i ∨ l=j ∨ l=k := by
  have le : G.degree z ≤ 3 := by
    rw [show G.degree z = data9[z] from r z]
    exact (by decide : ∀ z : Fin 10, z ∈ bot9 → data9[z]≤3) z m
  by_contra bad
  have il : l ≠ i := fun h => bad (.inl h)
  have jl : l ≠ j := fun h => bad (.inr (.inl h))
  have kl : l ≠ k := fun h => bad (.inr (.inr h))
  have h : Function.Injective hi := fun _ _ => hi_inj
  have nd : [hi l, hi i,hi j,hi k].Nodup := by simp [h.eq_iff,il,jl,kl,d,e,f]
  have sub : [hi l, hi i,hi j,hi k] ⊆ (List.finRange 10).filter (G.adj z) := by
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [edge,a,b,c]
  have lb : 4 ≤ G.degree z := (nd.subperm sub).length_le
  omega

/-- Among at most three neighbours, the missing edges have a common endpoint.
A pairwise nonadjacent triple would violate the cut bound. -/
private theorem center9 (r : G.Realizes data9) (z : Fin 10) :
    ∃ u : Fin 5, z ∈ bot9 → ∀ i j : Fin 5, i ≠ j →
      G.adj (hi i) (hi j) = false → G.adj z (hi i) = true →
      G.adj z (hi j) = true → u=i ∨ u=j := by
  classical
  by_cases p : ∃ i j, i ≠ j ∧ G.adj (hi i) (hi j) = false ∧
      G.adj z (hi i) = true ∧ G.adj z (hi j) = true
  · obtain ⟨i,j,d,a,b,c⟩ := p
    by_cases q : ∃ k, i≠k ∧ j≠k ∧ G.adj z (hi k) = true
    · obtain ⟨k,e,f,w⟩ := q
      cases l : G.adj (hi i) (hi k) with
      | true =>
        refine ⟨j,?_⟩
        intro m u v ne miss zu zv
        have cu := few9 r m d e f b c w zu
        have cv := few9 r m d e f b c w zv
        have rev := (G.adj_comm _ _).trans l
        grind
      | false =>
        have g : G.adj (hi j) (hi k) = true := by
          cases t : G.adj (hi j) (hi k) with
          | true => rfl
          | false => exact (no_triangle9 r d e f a l t).elim
        refine ⟨i,?_⟩
        intro m u v ne miss zu zv
        have cu := few9 r m d e f b c w zu
        have cv := few9 r m d e f b c w zv
        have rev := (G.adj_comm _ _).trans g
        grind
    · refine ⟨i,?_⟩
      intro _ u v ne _ zu zv
      have two : ∀ t, G.adj z (hi t) = true → i=t ∨ j=t := by
        intro t tt
        by_cases h : i=t
        · exact Or.inl h
        · exact Or.inr (Classical.byContradiction (fun l => q ⟨t,h,l,tt⟩))
      have := two u zu
      have := two v zv
      grind
  · exact ⟨0,fun _ i j d a b c => False.elim (p ⟨i,j,d,a,b,c⟩)⟩

private theorem star9 (z : Fin 10) (s : List (Fin 10))
    (edges : ∀ w ∈ s, G.adj w z = true) : G.connected (s ++ [z]) = true := by
  induction s with
  | nil => rfl
  | cons w s ih =>
    have link : (s ++ [z]).any (G.adj w) = true :=
      List.any_eq_true.mpr ⟨z,by simp,edges w (by simp)⟩
    have h := ih (fun v hv => edges v (by simp [hv]))
    rw [List.cons_append]
    cases s with
    | nil => exact Bool.and_eq_true_iff.mpr ⟨link,h⟩
    | cons => exact Bool.and_eq_true_iff.mpr ⟨link,h⟩

/-- The five vertices of degree six force a clique minor after one two is
appended. Each outside vertex is assigned to at most one branch set. -/
theorem nine_obstruction : ¬ SparseBoundary.Planaric [6,6,6,6,6,3,3,3,3,2] := by
  classical
  change ¬ SparseBoundary.Planaric data9
  rintro ⟨G,r,p⟩
  change Graph 10 at G
  let owner (z : Fin 10) := Classical.choose (center9 r z)
  have owns (z : Fin 10) := Classical.choose_spec (center9 r z)
  let b (i : Fin 5) := (bot9.filter (fun z => owner z == i && G.adj z (hi i))) ++ [hi i]
  have mem (z : Fin 10) (i : Fin 5) : z ∈ b i ↔
      (z ∈ bot9 ∧ owner z = i ∧ G.adj z (hi i) = true) ∨ z = hi i := by
    simp [b]
  have root (i : Fin 5) : hi i ∈ b i := (mem _ _).mpr (.inr rfl)
  have apart (i j : Fin 5) (neq : i ≠ j) : Graph.disjoint (b i) (b j) = true := by
    simp [Graph.disjoint,List.all_eq_true]
    intro z zi zj
    rcases (mem _ _).mp zi with ⟨mz,h,_⟩|rfl
    · rcases (mem _ _).mp zj with ⟨_,g,_⟩|rfl
      · exact neq (h.symm.trans g)
      · exact sep _ mz
    · rcases (mem _ _).mp zj with ⟨mz,_,_⟩|e
      · exact sep _ mz
      · exact neq (hi_inj e)
  have pairs (i j : Fin 5) (neq : i ≠ j) : G.links (b i) (b j) = true := by
    simp only [Graph.links,List.any_eq_true]
    cases e : G.adj (hi i) (hi j) with
    | true => exact ⟨hi i,root i,hi j,root j,e⟩
    | false =>
      obtain ⟨z,m,a,c⟩ := meet9 r neq e
      rcases owns z m i j neq e a c with h|h
      · exact ⟨z,(mem _ _).mpr (.inl ⟨m,h,a⟩),hi j,root j,c⟩
      · exact ⟨hi i,root i,z,(mem _ _).mpr (.inl ⟨m,h,c⟩),(G.adj_comm _ _).trans a⟩
  apply p.1
  refine ⟨b,List.all_eq_true.mpr ?_⟩
  intro i _
  refine Bool.and_eq_true_iff.mpr ⟨star9 _ _ ?_,List.all_eq_true.mpr ?_⟩
  · intro z hz
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp hz).2).2
  · intro j _
    by_cases eq : i=j
    · simp [eq,clique5]
    · exact Bool.and_eq_true_iff.mpr
        ⟨Bool.or_eq_true_iff.mpr (.inr (apart i j eq)),
         Bool.or_eq_true_iff.mpr (.inr (pairs i j eq))⟩

open PlanarDegreeSequences.Extremal PlanarDegreeSequences.Spectrum

/-- A single six-step construction. The only non-unit positive weight
is the three in the fifth step, which introduces the two extra vertices. -/
private def nine_code : StackCert.Code :=
  ⟨1,1,1,[(0,1,1,0),(1,1,1,0),(1,1,1,1),
          (0,1,1,1),(2,3,1,1),(0,1,1,1)]⟩

theorem nine_graphic : Graphic [6,6,6,6,6,3,3,3,3] := by
  let h : List ℕ := [6,6,6,6,6,3,3,3,3]
  have low : ∀ x ∈ h, 3 ≤ x := by decide
  have sum : h.sum + 12 = 6*h.length := by decide
  exact (graphic_iff_cap low sum).mpr (by decide)

theorem nine_tie : T [6,6,6,6,6,3,3,3,3] = 2 := by
  let h : List ℕ := [6,6,6,6,6,3,3,3,3]
  have low : ∀ x ∈ h, 3 ≤ x := by decide
  have sum : h.sum + 12 = 6*h.length := by decide
  have g : Graphic h := nine_graphic
  have lower : ¬ T h ≤ 1 := fun le =>
    nine_obstruction ((append_iff (by decide) low sum g 1).mpr le)
  have e : (nine_code.result.degrees ++ List.replicate nine_code.result.cost 2).Perm
      (h ++ List.replicate 2 2) := by unfold h; decide +kernel
  have up := (append_iff (by decide) low sum g 2).mp
    ((planaric_perm e).mp (StackCert.replay nine_code))
  change T h = 2
  omega

#print axioms nine_tie
#print axioms nine_graphic
end HalfBound.Strict
