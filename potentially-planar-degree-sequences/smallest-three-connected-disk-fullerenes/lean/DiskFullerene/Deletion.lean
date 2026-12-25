import DiskFullerene.Construction
import DiskFullerene.Separation

namespace DiskFullerene.Construction

open Vertex

/-- Neighbours to delete. In the two shortest strips the middle pair
    already forms an edge. Otherwise both middle spokes are removed. -/
private def removed (n : Nat) : Vertex → List Vertex
  | pole => if n ≤ 1 then [] else [spine 1, spine (n+2)]
  | cap s u => if u = 1 then [spine (if s then n+3 else 0)] else []
  | spine i =>
    if i = 0 then [cap false 1]
    else if i = n+3 then [cap true 1]
    else if i = 1 then [if n ≤ 1 then spine (n+2) else pole]
    else if i = n+2 then [if n ≤ 1 then spine 1 else pole]
    else []

private theorem removed_symm (n : Nat) (u v : Vertex) :
    v ∈ removed n u ↔ u ∈ removed n v := by
  cases u <;> cases v <;> simp only [removed]
  all_goals grind

/-- The spanning subgraph on the canonical vertex list. -/
def subAdj (n : Nat) (u v : Vertex) : Bool :=
  adj n u v && decide (v ∉ removed n u)

def subDegree (n : Nat) (u : Vertex) := (vertices n).countP (subAdj n u)

theorem subAdj_symm (n : Nat) (u v : Vertex) : subAdj n u v = subAdj n v u := by
  unfold subAdj
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [adj_symm, removed_symm]

theorem subAdj_loopless (n : Nat) (v : Vertex) : subAdj n v v = false := by
  simp [subAdj, adj_loopless]

theorem subAdj_sub {n : Nat} {u v : Vertex} (h : subAdj n u v = true) :
    adj n u v = true := by
  simp only [subAdj, Bool.and_eq_true] at h
  exact h.1

theorem sub_triangle (n : Nat) :
    subAdj n (.cap false 0) (.cap false 1) = true ∧
    subAdj n (.cap false 1) (.cap false 2) = true ∧
    subAdj n (.cap false 2) (.cap false 0) = true := by
  simp only [subAdj, removed]
  exact ⟨rfl, rfl, rfl⟩

private theorem remove_one (l : List Vertex) (nd : l.Nodup) (v : Vertex)
    (hv : v ∈ l) (p : Vertex → Bool) (hp : p v = true) :
    l.countP (fun u => p u && decide (u ≠ v)) + 1 = l.countP p := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hv with e | h
    · subst a
      have eq : l.countP (fun u => p u && decide (u ≠ v)) = l.countP p := by
        apply List.countP_congr
        intro u hu
        have ne : u ≠ v := by intro e; exact ha (e ▸ hu)
        simp [ne]
      rw [List.countP_cons, List.countP_cons, eq]
      simp [hp]
    · have ne : a ≠ v := by intro e; exact ha (e ▸ h)
      have := ih hl h
      rw [List.countP_cons, List.countP_cons]
      have hne : decide (a ≠ v) = true := by simp [ne]
      rw [hne, Bool.and_true]
      omega

private theorem keep_row {n : Nat} {v : Vertex} (r : removed n v = []) :
    subDegree n v = degree n v := by
  apply List.countP_congr
  intro u _
  simp [subAdj, r]

private theorem lose_one {n : Nat} {v w : Vertex}
    (r : removed n v = [w]) (hw : w ∈ vertices n) (e : adj n v w = true) :
    subDegree n v + 1 = degree n v := by
  refine Eq.trans ?_ (remove_one _ (vertices_nodup n) w hw (adj n v) e)
  apply congrArg (· + 1)
  apply List.countP_congr
  intro u _
  simp [subAdj, r]

private theorem mem_spine {n i : Nat} (hi : i < n+4) : spine i ∈ vertices n := by
  simp [vertices, hi]

theorem subDegreePole (n : Nat) :
    subDegree n pole = (if n ≤ 1 then n+12 else n+10) := by
  split
  next h => exact (keep_row (by simp [removed, h])).trans (degreePole n)
  next h =>
    let p := fun u => adj n pole u && decide (u ≠ spine 1)
    have e₁ : (vertices n).countP p + 1 = degree n pole :=
      remove_one _ (vertices_nodup n) (spine 1) (mem_spine (by omega)) (adj n pole) rfl
    have e₂ : subDegree n pole + 1 = (vertices n).countP p := by
      have hp : p (spine (n+2)) = true := by simp [p, adj]
      refine Eq.trans ?_ (remove_one _ (vertices_nodup n) (spine (n+2))
        (mem_spine (by omega)) p hp)
      apply congrArg (· + 1)
      apply List.countP_congr
      intro u _
      simp [subAdj, removed, h, p, and_assoc]
    rw [degreePole] at e₁
    omega

theorem subDegreeCap (n : Nat) (s : Bool) (u : Fin 10) :
    subDegree n (cap s u) = 5 := by
  by_cases h : u = 1
  · subst u
    have e : adj n (cap s 1) (spine (if s then n+3 else 0)) = true := by
      cases s <;> simp [adj, joinEdge, seamOne, show capEdge 1 11 = true by decide]
    have d := lose_one (by simp [removed]) (mem_spine (by split <;> omega)) e
    rw [degreeCap] at d
    simp at d
    omega
  · have h' : u.val ≠ 1 := fun he => h (Fin.ext he)
    rw [keep_row (by simp [removed, h]), degreeCap]
    simp [h']

private theorem mem_cap (n : Nat) (s : Bool) (u : Fin 10) : cap s u ∈ vertices n := by
  cases s <;> simp [vertices]

/-- Both ends must belong to the finite list. In particular, a walk cannot
    use a spine label outside the strip. -/
def subEdge (n : Nat) (u v : Vertex) : Prop :=
  u ∈ vertices n ∧ v ∈ vertices n ∧ subAdj n u v = true

private theorem from_pole (n : Nat) (v : Vertex) (hv : v ∈ vertices n) :
    Separation.Walk (subEdge n) pole v := by
  have hp : pole ∈ vertices n := by simp [vertices]
  cases v with
  | pole => exact .refl
  | cap s u =>
    -- The pole reaches every outer cap vertex directly. All edges inside
    -- the cap survive, including a path from local vertex 6 to its centre.
    have outer (i : Fin 10) (hi : 6 ≤ i.val) :
        Separation.Walk (subEdge n) pole (cap s i) := by
      refine .step .refl ⟨hp, mem_cap n s i, ?_⟩
      simp [subAdj, adj, removed, hi]
    have internal (i j : Fin 10) (edge : capEdge i.val j.val = true) :
        subEdge n (cap s i) (cap s j) := by
      refine ⟨mem_cap n s i, mem_cap n s j, ?_⟩
      simp [subAdj, adj, removed, edge]
    have centre := ((outer 6 (by decide)).step (internal 6 2 (by decide))).step
      (internal 2 0 (by decide))
    have casesCap : ∀ i : Fin 10, i = 0 ∨ 6 ≤ i.val ∨ capEdge 0 i.val = true := by
      decide
    rcases casesCap u with rfl | hu | edge
    · exact centre
    · exact outer u hu
    · exact centre.step (internal 0 u edge)
  | spine i =>
    -- Even when the two middle spokes are absent, the two outermost
    -- spokes and the first and last edges of the spine remain.
    have spoke (j : Nat) (mem : spine j ∈ vertices n) (h₁ : j ≠ 1) (h₂ : j ≠ n+2) :
        Separation.Walk (subEdge n) pole (spine j) := by
      refine .step .refl ⟨hp, mem, ?_⟩
      simp [subAdj, adj, removed, h₁, h₂]
    by_cases h₁ : i = 1
    · subst i
      have mem : spine 0 ∈ vertices n := mem_spine (by omega)
      refine (spoke 0 mem (by omega) (by omega)).step ⟨mem, hv, ?_⟩
      simp [subAdj, adj, stripEdge, removed]
    by_cases h₂ : i = n+2
    · subst i
      have mem : spine (n+3) ∈ vertices n := mem_spine (by omega)
      refine (spoke (n+3) mem (by omega) (by omega)).step ⟨mem, hv, ?_⟩
      simp [subAdj, adj, stripEdge, removed]
    exact spoke i hv h₁ h₂

/-- All vertices of the spanning subgraph are joined by walks of retained edges. -/
theorem deletion_connected (n : Nat) (u v : Vertex)
    (hu : u ∈ vertices n) (hv : v ∈ vertices n) :
    Separation.Walk (subEdge n) u v := by
  have sym (x y : Vertex) (h : subEdge n x y) : subEdge n y x :=
    ⟨h.2.1, h.1, (subAdj_symm n y x).trans h.2.2⟩
  exact ((from_pole n u hu).symm sym).trans (from_pole n v hv)

private theorem end_spine {n i : Nat} (hi : i < n+4) (outer : i < 2 ∨ n+2 ≤ i) :
    ∃ w ∈ vertices n, removed n (spine i) = [w] ∧ adj n (spine i) w = true := by
  have e : capEdge 1 11 = true := by decide
  have p : pole ∈ vertices n := by simp [vertices]
  have pos : i = 0 ∨ i = 1 ∨ i = n+2 ∨ i = n+3 := by omega
  rcases pos with rfl | rfl | rfl | rfl
  · exact ⟨_, mem_cap n false 1, rfl, by simp [adj, joinEdge, seamOne, e]⟩
  · by_cases h : n ≤ 1
    · exact ⟨_, mem_spine (i := n+2) (by omega), by simp [removed, h],
        by simp [adj, stripEdge]; omega⟩
    · exact ⟨_, p, by simp [removed, h], rfl⟩
  · by_cases h : n ≤ 1
    · exact ⟨_, mem_spine (i := 1) (by omega), by simp [removed, h],
        by simp [adj, stripEdge]; omega⟩
    · exact ⟨_, p, by simp [removed, h], rfl⟩
  · exact ⟨_, mem_cap n true 1, by simp [removed], by simp [adj, joinEdge, seamOne, e]⟩

theorem subDegreeSpine (n i : Nat) (hi : i < n+4) :
    subDegree n (spine i) = 5 := by
  have d := degreeSpine n i hi
  by_cases h : i < 2 ∨ n+2 ≤ i
  · obtain ⟨w, hw, r, e⟩ := end_spine hi h
    have := lose_one r hw e
    simp only [h, ite_true] at d
    omega
  · have r : removed n (spine i) = [] := by unfold removed; grind
    rw [keep_row r, d]
    simp [h]

theorem subDegree_other {n : Nat} {v : Vertex} (hv : v ∈ vertices n) (hne : v ≠ pole) :
    subDegree n v = 5 := by
  cases v with
  | pole => exact (hne rfl).elim
  | cap s u => exact subDegreeCap n s u
  | spine i => exact subDegreeSpine n i (by simpa [vertices] using hv)

/-- Choose the original pole degree to be m in the two short cases,
    and m+2 otherwise. The strip index is the original degree minus 12. -/
def deletionIndex (m : Nat) : Nat := if m ≤ 13 then m-12 else m-10

theorem deletion_spec {m : Nat} (hm : 12 ≤ m) :
    (vertices (deletionIndex m)).length = (if m ≤ 13 then m+13 else m+15) ∧
    subDegree (deletionIndex m) pole = m ∧
    ∀ v ∈ vertices (deletionIndex m), v ≠ pole → subDegree (deletionIndex m) v = 5 := by
  refine ⟨?_, ?_, fun _ hv hne => subDegree_other hv hne⟩
  · rw [vertexCount]
    unfold deletionIndex
    split <;> omega
  · rw [subDegreePole]
    unfold deletionIndex
    split <;> split <;> omega

/-- Both prescribed degrees occur, and no others occur. -/
theorem deletion_degrees {m : Nat} (hm : 12 ≤ m) (d : Nat) :
    (∃ v ∈ vertices (deletionIndex m), subDegree (deletionIndex m) v = d) ↔
      d = 5 ∨ d = m := by
  obtain ⟨_, hp, other⟩ := deletion_spec hm
  constructor
  · rintro ⟨v, hv, rfl⟩
    by_cases h : v = pole
    · exact Or.inr (h ▸ hp)
    · exact Or.inl (other v hv h)
  · rintro (rfl | rfl)
    · exact ⟨_, mem_cap _ false 0, subDegreeCap _ _ _⟩
    · exact ⟨pole, by simp [vertices], hp⟩

/-- Multiplicities of the two degrees after deletion. -/
theorem deletion_inventory {m : Nat} (hm : 12 ≤ m) :
    let n := deletionIndex m
    (vertices n).countP (fun v => subDegree n v == m) = 1 ∧
    (vertices n).countP (fun v => subDegree n v == 5) =
      (if m ≤ 13 then m+12 else m+14) := by
  let n := deletionIndex m
  have hp : pole ∈ vertices n := by simp [vertices]
  have hd : subDegree n pole = m := (deletion_spec hm).2.1
  have ne : 5 ≠ m := by omega
  constructor
  · let p := fun v => subDegree n v == m
    have e := remove_one _ (vertices_nodup n) pole hp p (by simp [p, hd])
    have zero : (vertices n).countP (fun v => p v && decide (v ≠ pole)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro v hv
      by_cases h : v = pole
      · simp [h]
      · simp [p, subDegree_other hv h, ne]
    rw [zero] at e
    exact e.symm
  · have e := remove_one _ (vertices_nodup n) pole hp (fun _ => true) rfl
    have eq : (vertices n).countP (fun v => subDegree n v == 5) =
        (vertices n).countP (fun v => true && decide (v ≠ pole)) := by
      apply List.countP_congr
      intro v hv
      by_cases h : v = pole
      · simp [h, hd, Ne.symm ne]
      · simp [subDegree_other hv h, h]
    rw [eq]
    have sz : (vertices n).length = (if m ≤ 13 then m+13 else m+15) :=
      (deletion_spec hm).1
    simp only [List.countP_true, sz] at e
    split at e <;> split <;> omega

end DiskFullerene.Construction
