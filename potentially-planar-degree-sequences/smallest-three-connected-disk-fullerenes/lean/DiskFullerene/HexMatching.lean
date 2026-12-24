import DiskFullerene.Construction

namespace DiskFullerene.Construction

open Vertex

/-- A perfect matching in the subgraph induced by the degree-six vertices.
    The values of the pairing function outside this subgraph are immaterial. -/
def HexMatching (n : Nat) : Prop :=
  ∃ mate : Vertex → Vertex, ∀ v ∈ vertices n, degree n v = 6 →
    mate v ∈ vertices n ∧ degree n (mate v) = 6 ∧ mate v ≠ v ∧
    mate (mate v) = v ∧ adj n v (mate v) = true

private def leftTriple (v : Vertex) : Prop :=
  v = cap false 1 ∨ v = spine 0 ∨ v = spine 1

private theorem six_iff (n : Nat) (v : Vertex) :
    v ∈ vertices n ∧ degree n v = 6 ↔
      leftTriple v ∨ v = cap true 1 ∨ v = spine (n+2) ∨ v = spine (n+3) := by
  cases v with
  | pole => simp [leftTriple, degreePole]
  | cap s u =>
    cases s <;> simp [leftTriple, vertices, degreeCap, Fin.ext_iff]
  | spine i =>
    have mem : spine i ∈ vertices n ↔ i < n+4 := by simp [vertices]
    by_cases hi : i < n+4
    · simp [leftTriple, mem, hi, degreeSpine n i hi]
      omega
    · simp [leftTriple, mem, hi]
      omega

/-- For n ≥ 2 no edge between degree-six vertices leaves the left triple. -/
private theorem left_closed {n : Nat} (hn : 2 ≤ n) {v w : Vertex}
    (hv : leftTriple v) (hw : w ∈ vertices n ∧ degree n w = 6)
    (edge : adj n v w = true) : leftTriple w := by
  rcases (six_iff n w).mp hw with h | rfl | rfl | rfl
  · exact h
  all_goals
    rcases hv with rfl | rfl | rfl <;>
      simp [adj, joinEdge, seamZero, seamOne, stripEdge] at edge <;> omega

private theorem noMatching {n : Nat} (hn : 2 ≤ n) : ¬ HexMatching n := by
  rintro ⟨mate, h⟩
  have step (v : Vertex) (hv : leftTriple v) :
      leftTriple (mate v) ∧ mate v ≠ v ∧ mate (mate v) = v := by
    obtain ⟨mem, deg⟩ := (six_iff n v).mpr (Or.inl hv)
    obtain ⟨mem', deg', ne, inv, edge⟩ := h v mem deg
    exact ⟨left_closed hn hv ⟨mem', deg'⟩ edge, ne, inv⟩
  have a := step (cap false 1) (Or.inl rfl)
  have b := step (spine 0) (Or.inr (Or.inl rfl))
  have c := step (spine 1) (Or.inr (Or.inr rfl))
  unfold leftTriple at a b c
  grind

/-- Match each cap vertex to the outermost spine vertex at that end,
    and pair the two remaining vertices across the strip. -/
private def shortMate (n : Nat) : Vertex → Vertex
  | cap false _ => spine 0
  | cap true _ => spine (n+3)
  | spine i =>
    if i = 0 then cap false 1 else if i = 1 then spine (n+2)
    else if i = n+2 then spine 1 else cap true 1
  | pole => pole

private theorem shortMatching {n : Nat} (hn : n = 0 ∨ n = 1) : HexMatching n := by
  refine ⟨shortMate n, ?_⟩
  intro v mem deg
  rcases (six_iff n v).mp ⟨mem, deg⟩ with (rfl | rfl | rfl) | rfl | rfl | rfl
  all_goals rcases hn with rfl | rfl <;> decide

theorem hexMatching_iff (n : Nat) : HexMatching n ↔ n = 0 ∨ n = 1 := by
  constructor
  · intro h
    by_cases hn : 2 ≤ n
    · exact (noMatching hn h).elim
    · omega
  · exact shortMatching

end DiskFullerene.Construction
