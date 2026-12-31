import EliminationResult

/-! §3.1. The numerical base of the eight matching tests.

Positions in the table occur in the order Q, A, X₀, X₁, Y₁, Y₂, Y₃,
X₂, X₃, I, R. Thus both unions in the first matching occupy intervals.
The increasing bijection between two intervals just indexes markers.
The disjointness statement below allows arbitrary bijections. -/
namespace Recognition.RevisionBase
open Reduction EliminationResult

def bonus : Nat → List Nat
  | 0 => [0,0,0]
  | m+1 => [4,4,0,4] ++ bonus m

def core (m : Nat) := List.zipWith (·+·) (skeletonBase m) (bonus m)
def mass (I : Instance) := I.bins * I.capacity
def s (I : Instance) := 4 * mass I + 14 * I.bins + 3

def q (I : Instance) : List Nat :=
  core I.bins ++
  List.replicate (3*I.bins + 2*mass I) 4 ++
  List.replicate (3*I.bins) 3 ++
  List.replicate (2*mass I) 4 ++
  I.weights.map (fun w => 5+4*w) ++
  List.replicate I.bins (12+4*I.capacity)

private theorem base_length (m : Nat) : (skeletonBase m).length = 4*m+3 := by
  cases m <;> simp [skeletonBase]; omega

theorem bonus_length (m : Nat) : (bonus m).length = 4*m+3 := by
  induction m with
  | zero => rfl
  | succ _ ih => simp [bonus, ih]; omega

private theorem zip_sum (as bs : List Nat) (h : as.length = bs.length) :
    (List.zipWith (·+·) as bs).sum = as.sum + bs.sum := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih bs h]; omega

theorem core_length (m : Nat) : (core m).length = 4*m+3 := by
  simp [core, base_length, bonus_length]

theorem core_sum (m : Nat) : (core m).sum = 36*m+6 := by
  have b : (skeletonBase m).sum + 12 = 6*(4*m+3) := by
    cases m <;> simp [skeletonBase]; omega
  have u : (bonus m).sum = 12*m := by
    clear b
    induction m with
    | zero => rfl
    | succ _ ih => simp [bonus, ih]; omega
  unfold core
  rw [zip_sum _ _ (by rw [base_length,bonus_length])]
  omega

theorem core_bounds (m : Nat) (hm : 0 < m) (d : Nat) (hd : d ∈ core m) :
    3 ≤ d ∧ d ≤ 10 := by
  have bound (a : Nat) (ha : a ∈ skeletonBase m) : 3 ≤ a ∧ a ≤ 6 := by
    cases m with
    | zero => omega
    | succ m => simp [skeletonBase] at ha; rcases ha with h|h|h|h|h|h|h <;> omega
  have bb (k : Nat) : ∀ a ∈ bonus k, a ≤ 4 := by
    induction k with
    | zero => simp [bonus]
    | succ _ ih => simpa [bonus] using ih
  unfold core at hd
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp hd
  simp only [List.getElem_zipWith] at h
  have H := bound _ (List.getElem_mem (l := skeletonBase m) (n := j)
    (by simpa [base_length, bonus_length] using hj))
  have K := bb m _ (List.getElem_mem (l := bonus m) (n := j)
    (by simpa [base_length, bonus_length] using hj))
  omega

theorem q_length (I : Instance) (h : Valid I) : (q I).length = s I := by
  simp [q,s,core_length,h.2.1]
  omega

theorem euler (I : Instance) (h : Valid I) : (q I).sum + 12 = 6*(q I).length := by
  have item_sum (ws : List Nat) : (ws.map (fun w => 5+4*w)).sum = 5*ws.length + 4*ws.sum := by
    induction ws with
    | nil => simp
    | cons w ws ih => simp [ih]; omega
  rw [q_length _ h]
  simp [q, s, core_sum, item_sum, h.2.1, h.2.2.1, mass, Nat.mul_add,
    Nat.mul_left_comm I.bins 4 I.capacity]
  omega

theorem q_valid (I : Instance) (h : Valid I) : TableValid (q I) := by
  have hm := h.1
  have hb : I.capacity ≤ mass I := by simpa [mass] using Nat.mul_le_mul_right I.capacity hm
  have n := q_length I h
  unfold s at n
  refine ⟨by omega, euler _ h, ?_⟩
  intro d hd
  simp only [q, List.mem_append, List.mem_map] at hd
  rcases hd with ((((hd|hd)|hd)|hd)|⟨w,hw,rfl⟩)|hd
  · have := core_bounds _ hm _ hd; omega
  · have := List.eq_of_mem_replicate hd; omega
  · have := List.eq_of_mem_replicate hd; omega
  · have := List.eq_of_mem_replicate hd; omega
  · have := h.2.2.2 w hw; omega
  · have := List.eq_of_mem_replicate hd; omega

/-- Starting position of each type. The three cap types subdivide one interval. -/
def startA (I : Instance) := 4*I.bins + 3
def startX0 (I : Instance) := startA I + 3*I.bins
def startX1 (I : Instance) := startX0 I + mass I
def startY (I : Instance) := startX1 I + mass I
def startX2 (I : Instance) := startY I + 3*I.bins
def startX3 (I : Instance) := startX2 I + mass I
def startI (I : Instance) := startX3 I + mass I
def startR (I : Instance) := startI I + 3*I.bins

def left (I : Instance) : Nat → Nat
  | 0 => startA I
  | 1 => startX1 I
  | 2 => startX2 I
  | 3 => startX0 I
  | 4 => startY I
  | 5 => startY I
  | 6 => startY I + I.bins
  | 7 => startY I + 2*I.bins
  | _ => 0

def right (I : Instance) : Nat → Nat
  | 0 => startX1 I
  | 1 => startX2 I
  | 2 => startX3 I
  | 3 => startX3 I
  | 4 => startI I
  | 5 => startR I
  | 6 => startR I
  | 7 => startR I
  | _ => 0

def width (I : Instance) : Nat → Nat
  | 0 => 3*I.bins + mass I
  | 1 | 2 | 3 => mass I
  | 4 => 3*I.bins
  | 5 | 6 | 7 => I.bins
  | _ => 0

private theorem eight {c : Nat} (h : c < 8) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega

theorem intervals (I : Instance) {c : Nat} (hc : c < 8) :
    left I c + width I c ≤ right I c ∧ right I c + width I c ≤ s I := by
  rcases eight hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [left,right,width,startR,startI,startX3,startX2,startY,startX1,startX0,startA,s] <;>
    omega

set_option maxHeartbeats 1500000 in
/-- Even after re-pairing the two sides independently in every colour,
a candidate pair determines its colour. -/
theorem apart (I : Instance) {c d : Nat} (hc : c < 8) (hd : d < 8)
    {x y : Nat} (xc : left I c ≤ x ∧ x < left I c + width I c)
    (xd : left I d ≤ x ∧ x < left I d + width I d)
    (yc : right I c ≤ y ∧ y < right I c + width I c)
    (yd : right I d ≤ y ∧ y < right I d + width I d) : c = d := by
  rcases eight hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases eight hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [left,right,width,startR,startI,startX3,startX2,startY,startX1,startX0] at * <;>
    omega

def edge (I : Instance) (c i : Nat) : Edge := ⟨left I c+i, right I c+i, c⟩
def group (I : Instance) (c : Nat) := (List.range (width I c)).map (edge I c)
def edges (I : Instance) := (List.range 8).flatMap (group I)

theorem mem_group {I : Instance} {c : Nat} {e : Edge} :
    e ∈ group I c ↔ ∃ i < width I c, edge I c i = e := by
  simp [group]

theorem mem_edges {I : Instance} {e : Edge} :
    e ∈ edges I ↔ ∃ c < 8, ∃ i < width I c, edge I c i = e := by
  simp only [edges, List.mem_flatMap, List.mem_range, mem_group]

private theorem range8 : List.range 8 = [0,1,2,3,4,5,6,7] := rfl

theorem edges_length (I : Instance) : (edges I).length = 4*mass I + 9*I.bins := by
  simp [edges, range8, group, width]
  omega

theorem edges_nodup (I : Instance) : (edges I).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro c _
    apply List.Nodup.map _ List.nodup_range
    intro i j h
    exact Nat.add_left_cancel (congrArg Edge.left h)
  · apply List.nodup_range.pairwise_of_forall_ne
    intro a _ b _ hab e ha hb
    obtain ⟨i,_,rfl⟩ := mem_group.mp ha
    obtain ⟨j,_,eq⟩ := mem_group.mp hb
    exact hab (congrArg Edge.color eq.symm)

def inst (I : Instance) (h : Valid I) : Prescription where
  degrees := q I
  edges := edges I
  colours := 8
  increasing := by
    intro e he
    obtain ⟨c,hc,i,hi,rfl⟩ := mem_edges.mp he
    have := intervals I hc
    rw [q_length _ h]
    simp only [edge]
    omega
  unique := edges_nodup I
  sameColour := by
    intro a ha b hb l r
    obtain ⟨c,hc,i,hi,rfl⟩ := mem_edges.mp ha
    obtain ⟨d,hd,j,hj,rfl⟩ := mem_edges.mp hb
    simp only [edge] at l r ⊢
    exact apart I hc hd (x := left I c+i) (y := right I c+i)
      (by omega) (by omega) (by omega) (by omega)
  proper := by
    intro a ha b hb hcol
    obtain ⟨c,hc,i,hi,rfl⟩ := mem_edges.mp ha
    obtain ⟨d,_,j,hj,rfl⟩ := mem_edges.mp hb
    change c = d at hcol
    subst d
    have := intervals I hc
    simp only [edge]
    constructor
    · intro eq
      have : i = j := by omega
      rw [this]
    · omega

theorem colours (I : Instance) (h : Valid I) : (inst I h).colours = 8 := rfl

theorem base_valid (I : Instance) (h : Valid I) : BaseValid (inst I h) := by
  refine ⟨q_valid I h, ?_⟩
  change (edges I).length ≤ 3*(q I).length-6
  rw [edges_length, q_length _ h]
  unfold s
  omega

private theorem filter_group (I : Instance) (c d : Nat) :
    (group I d).filter (·.color == c) = if d = c then group I d else [] := by
  split
  · apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_group.mp he
    simp_all [edge]
  · apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_group.mp he
    simp_all [edge]

theorem class_edges (I : Instance) (h : Valid I) {c : Nat} (hc : c < 8) :
    (matchingClass (inst I h) c).map Mark.edge = group I c := by
  have m : (markers (inst I h)).map Mark.edge = edges I := by
    rw [markers, List.map_map]
    exact List.zipIdx_map_fst 0 _
  have f : (edges I).filter (·.color == c) = group I c := by
    simp only [edges, List.filter_flatMap, filter_group, range8]
    rcases eight hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  rw [← f, ← m, List.filter_map]
  rfl

#print axioms q_valid
#print axioms base_valid
#print axioms apart
#print axioms class_edges

end Recognition.RevisionBase
