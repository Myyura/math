import Mathlib.Data.Finset.Card

/-! Face order for the triangular-boundary construction of Proposition 4.4.
The vertices counted here occur in both a prefix and its complementary
suffix. We use triples with explicit names, without a ClosedTrace run. -/
namespace Recognition.TriangleOrder

inductive Vertex
  | A | B | C
  | z (side slot : ℕ)
  | u (side slot : ℕ)
  | v (side slot : ℕ)
  | x (side slot step : ℕ)
deriving DecidableEq

open Vertex
abbrev Face := Vertex × Vertex × Vertex
def corners (f : Face) := [f.1, f.2.1, f.2.2]

/-- The two sides share exactly the names A, B and C. -/
def spine (s i : ℕ) : Vertex := if i = 0 then C else z s i

structure Time where
  side : ℕ
  slot : ℕ
  step : ℕ

/-- In zero-based slot i take p = zᵢ and q = zᵢ₊₁. Read Bpq, then the filling of Apq. The vertex x₀ is w.
A chain step joins xⱼ and xⱼ₊₁ to the two ends of uv. -/
def triangles (m : ℕ) (len : ℕ → ℕ → ℕ) (t : Time) : List Face :=
  let s := t.side
  let i := t.slot
  let j := t.step
  let p := spine s i
  let q := z s (i+1)
  let a := u s i
  let b := v s i
  let w := x s i 0
  if i = m then [(A,B,p)] else
    (if j = 0 then
      [(B,p,q), (A,p,a), (A,q,a), (p,a,b), (p,q,b), (q,a,w), (q,b,w)]
     else []) ++
    (if j = len s i then [(a,b,x s i j)] else
      [(a,x s i j,x s i (j+1)), (b,x s i j,x s i (j+1))])

/-- The last slot contributes only the cap ABzₘ. -/
def times (m : ℕ) (len : ℕ → ℕ → ℕ) : List Time :=
  (List.range 2).flatMap fun s =>
    (List.range (m+1)).flatMap fun i =>
      (List.range (if i = m then 1 else len s i + 1)).map fun j => ⟨s,i,j⟩

private def before (a b : Time) :=
  a.side ≤ b.side ∧ (a.side = b.side → a.slot ≤ b.slot) ∧
    (a.side = b.side → a.slot = b.slot → a.step ≤ b.step)

private theorem sorted (m : ℕ) (len : ℕ → ℕ → ℕ) :
    (times m len).Pairwise before := by
  refine List.pairwise_flatMap.mpr ⟨fun s _ => ?_, List.pairwise_lt_range.imp ?_⟩
  · refine List.pairwise_flatMap.mpr ⟨fun i _ => ?_, List.pairwise_lt_range.imp ?_⟩
    · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp
        fun h => ⟨le_rfl, fun _ => le_rfl, fun _ _ => h.le⟩)
    · intro i j lt a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact ⟨le_rfl, fun _ => lt.le, fun _ bad => (lt.ne bad).elim⟩
  · intro s t lt a ha b hb
    obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨lt.le, fun bad => (lt.ne bad).elim, fun bad => (lt.ne bad).elim⟩

-- Include the seam throughout. At slot zero the unused name z s 0
-- makes this a uniform upper bound even though p is actually C.
private def frame (t : Time) : List Vertex :=
  let s := t.side
  let i := t.slot
  [A,B,C,z s i,z s (i+1),u s i,v s i,x s i t.step,x s i (t.step+1)]

-- Every vertex belongs to a consecutive interval of frames.
private theorem between {a b c : Time} (ab : before a b) (bc : before b c)
    {y : Vertex} (ha : y ∈ frame a) (hc : y ∈ frame c) : y ∈ frame b := by
  unfold before at ab bc
  cases y <;> simp [frame] at ha hc ⊢ <;> omega

private theorem local_corners (m : ℕ) (len : ℕ → ℕ → ℕ) (t : Time) :
    ∀ f ∈ triangles m len t, ∀ y ∈ corners f, y ∈ frame t := by
  obtain ⟨s,i,j⟩ := t
  simp only [triangles]
  split
  · by_cases hi : i = 0 <;> simp [spine, hi, corners, frame]
  · split <;> split <;> subst_vars <;>
      by_cases hi : i = 0 <;> simp [spine, hi, corners, frame]

private def schedule (m : ℕ) (len : ℕ → ℕ → ℕ) :=
  (times m len).flatMap fun t => (triangles m len t).map fun f => (t,f)

private theorem ordered (m : ℕ) (len : ℕ → ℕ → ℕ) :
    (schedule m len).Pairwise (fun a b => before a.1 b.1) := by
  refine List.pairwise_flatMap.mpr ⟨fun t _ => ?_, (sorted m len).imp ?_⟩
  · exact List.pairwise_map.mpr (List.pairwise_of_forall (by simp [before]))
  · intro s t le a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact le

private theorem incident {m : ℕ} {len : ℕ → ℕ → ℕ} {a : Time × Face}
    (h : a ∈ schedule m len) {y : Vertex} (mem : y ∈ corners a.2) :
    y ∈ frame a.1 := by
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
  exact local_corners m len t f hf _ mem

/-- Read the two disks in sequence, with m side slots per disk. -/
def order (m : ℕ) (len : ℕ → ℕ → ℕ) : List Face :=
  (schedule m len).map Prod.snd

def vertices (fs : List Face) := (fs.flatMap corners).toFinset

-- Use the first unread face as the middle frame. This also handles
-- a cut strictly inside a group of faces with an identical time stamp.
private theorem cut (m : ℕ) (len : ℕ → ℕ → ℕ) (p q : List (Time × Face))
    (eq : schedule m len = p ++ q) :
    (vertices (p.map Prod.snd) ∩ vertices (q.map Prod.snd)).card ≤ 9 := by
  cases q with
  | nil => simp [vertices]
  | cons b q =>
    have sort := ordered m len
    rw [eq, List.pairwise_append] at sort
    apply le_trans (b := (frame b.1).toFinset.card) _ (List.toFinset_card_le _)
    apply Finset.card_le_card
    intro y hy
    simp only [vertices, Finset.mem_inter, List.mem_toFinset, List.mem_flatMap] at hy
    obtain ⟨⟨f,hf,fy⟩,⟨g,hg,gy⟩⟩ := hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
    have ab := sort.2.2 a ha b (by simp)
    have bc : before b.1 c.1 := by
      rcases List.mem_cons.mp hc with rfl | h
      · simp [before]
      · exact (List.pairwise_cons.mp sort.2.1).1 c h
    exact List.mem_toFinset.mpr (between ab bc
      (incident (m:=m) (len:=len) (eq ▸ List.mem_append_left _ ha) fy)
      (incident (m:=m) (len:=len) (eq ▸ List.mem_append_right _ hc) gy))

/-- Every cut has at most nine vertices incident with a face on each side.
There is no restriction on the lengths or on the position of the cut. -/
theorem mixed_bound (m : ℕ) (len : ℕ → ℕ → ℕ) (k : ℕ) :
    let fs := order m len
    (vertices (fs.take k) ∩ vertices (fs.drop k)).card ≤ 9 := by
  simp only [order, ← List.map_take, ← List.map_drop]
  exact cut m len _ _ (List.take_append_drop k (schedule m len)).symm

end Recognition.TriangleOrder
