import SparseBoundary.Cut
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Fin.VecNotation

/-!
# A common obstruction at seven core vertices

Use the cut between the three largest vertices and the rest. The
resulting biclique model has five singleton bags. The last one is
either a singleton or the ends of one edge, giving a subdivision
with at most one subdivided edge.
-/
namespace HalfBound.Strict
open SparseBoundary SparseBoundary.Graph
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {n : ℕ} {G : Graph n} {x y z a b u v : Fin n}

/-- A connected set with a neighbour at each pole supplies the sixth bag. -/
private theorem sixth_bag (W : List (Fin n))
    (nd : ([x,y,z,a,b] ++ W).Nodup) (conn : G.connected W = true)
    (ea : ∀ i ∈ [x,y,z], G.adj i a = true)
    (eb : ∀ i ∈ [x,y,z], G.adj i b = true)
    (ew : ∀ i ∈ [x,y,z], ∃ w ∈ W, G.adj i w = true) :
    ¬ G.Planar := by
  intro plane
  apply plane.2
  have ea' : ∀ i ∈ [x,y,z], G.adj a i = true :=
    fun i h => (G.adj_comm ..).trans (ea i h)
  have eb' : ∀ i ∈ [x,y,z], G.adj b i = true :=
    fun i h => (G.adj_comm ..).trans (eb i h)
  have ew' : ∀ i ∈ [x,y,z], ∃ w ∈ W, G.adj w i = true := by
    intro i hi
    obtain ⟨w,hw,e⟩ := ew i hi
    exact ⟨w,hw,(G.adj_comm ..).trans e⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at ea eb ea' eb' ew ew'
  simp at nd
  refine ⟨![[x],[y],[z],[a],[b],W],?_⟩
  rw [minorTest,show List.finRange 6=[0,1,2,3,4,5] by decide]
  simp [biclique33,connected,disjoint,links,List.any_eq_true,conn,ea,eb,ea',eb',ew,ew']

  clear ea eb ea' eb' ew ew' plane conn
  grind

/-- Each pole misses at most one vertex other than itself. -/
private theorem sees_pair {i : Fin n} (deg : n ≤ G.degree i + 2)
    (nd : [i,u,v].Nodup) : G.adj i u = true ∨ G.adj i v = true := by
  by_contra bad
  have noU : G.adj i u = false := Bool.eq_false_iff.mpr (fun h => bad (.inl h))
  have noV : G.adj i v = false := Bool.eq_false_iff.mpr (fun h => bad (.inr h))
  have sub : [i,u,v] ⊆ (List.finRange n).filter (fun j => !G.adj i j) := by
    intro w hw
    simp at hw
    rcases hw with rfl|rfl|rfl <;> simp [noU,noV]
  have lb := (nd.subperm sub).length_le
  have eq := (List.filter_append_perm (G.adj i) (List.finRange n)).length_eq
  rw [List.length_append,List.length_finRange] at eq
  unfold degree at deg
  simp only [List.length_cons,List.length_nil] at lb
  omega

/-- Reorder the four cubic vertices by the number of neighbours in Y. -/
private theorem sort_four (f : Fin n → ℕ) (D : List (Fin n)) (size : D.length=4) :
    ∃ a b u v, [a,b,u,v].Perm D ∧ f a ≤ f b ∧ f b ≤ f u ∧ f u ≤ f v := by
  let le := fun i j => decide (f i ≤ f j)
  let s := D.mergeSort le
  have eq : s.Perm D := List.mergeSort_perm ..
  have sorted : s.Pairwise (fun i j => f i ≤ f j) := by
    simpa [s,le] using List.pairwise_mergeSort (le:=le) (by simp [le]; omega)
      (by simp [le]; omega) D
  have len := eq.length_eq
  match s with
  | [a,b,u,v] =>
    simp [List.pairwise_cons] at sorted
    exact ⟨a,b,u,v,eq,by omega,by omega,by omega⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ =>
    simp only [List.length_cons,List.length_nil] at len; omega

/-- A degree-three vertex isolated in Y is adjacent to all three poles. -/
private theorem all_three {Y : List (Fin n)} (order : [x,y,z] ++ Y = List.finRange n)
    (deg : G.degree a = 3) (none : G.neighboursIn a Y = 0) :
    ∀ i ∈ [x,y,z], G.adj i a = true := by
  unfold degree at deg
  unfold neighboursIn at none
  rw [← order,List.filter_append,List.length_append,none,Nat.add_zero] at deg
  intro i hi
  exact (G.adj_comm ..).trans (List.length_filter_eq_length_iff.mp deg i hi)

/-- If three almost-universal vertices have four more incidences than
the rest combined, four cubic vertices outside them force a biclique
subdivision. In the two-vertex bag case the ends each have exactly two
neighbours among the poles and their union sees all three. -/
theorem seven_cut {D L : List (Fin n)}
    (order : [x,y,z] ++ (D ++ L) = List.finRange n)
    (size : D.length = 4) (low : ∀ i ∈ D, G.degree i = 3)
    (high : ∀ i ∈ [x,y,z], n ≤ G.degree i + 2)
    (balance : ([x,y,z].map G.degree).sum = ((D ++ L).map G.degree).sum + 4) :
    ¬ G.Planar := by
  let Y := D ++ L
  have cap : G.arcs [x,y,z] [x,y,z] ≤ 6 := by
    have row (i) (hi : i ∈ [x,y,z]) : G.neighboursIn i [x,y,z] ≤ 2 := by
      have bound := List.length_filter_le (G.adj i) [x,y,z]
      have ne : ([x,y,z].filter (G.adj i)).length ≠ [x,y,z].length := by
        intro eq
        have self := List.length_filter_eq_length_iff.mp eq i hi
        simp at self
      unfold neighboursIn
      simp only [List.length_cons,List.length_nil] at bound ne
      omega
    have hx := row x (by simp)
    have hy := row y (by simp)
    have hz := row z (by simp)
    simp only [arcs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  have budget : G.arcs Y Y ≤ 2 := by
    have cut := G.cut_balance [x,y,z] (D ++ L) order
    unfold Y
    omega
  let f := fun i => G.neighboursIn i Y
  obtain ⟨a,b,u,v,perm,ab,bu,uv⟩ := sort_four f D size
  have order' : ([x,y,z] ++ ([a,b,u,v] ++ L)).Nodup := by
    apply ((perm.append_right L).append_left [x,y,z]).nodup_iff.mpr
    rw [order]
    exact List.nodup_finRange _
  have distinct : [x,y,z,a,b,u,v].Nodup :=
    (List.nodup_append (l₁:=[x,y,z,a,b,u,v]) (l₂:=L)).mp order' |>.1
  have degs : f a + (f b + (f u + (f v + (L.map f).sum))) ≤ 2 := by
    have eq := ((perm.append_right L).map f).sum_nat
    exact eq.le.trans budget
  have cubic (i) (hi : i ∈ [a,b,u,v]) := low i (perm.mem_iff.mp hi)
  have edgeA := all_three order (cubic a (by simp)) (show f a=0 by omega)
  have edgeB := all_three order (cubic b (by simp)) (show f b=0 by omega)
  by_cases iso : f u=0
  · have edgeU := all_three order (cubic u (by simp)) iso
    apply sixth_bag [u] (((List.nodup_append (l₁:=[x,y,z,a,b,u]) (l₂:=[v])).mp distinct).1) rfl edgeA edgeB
    exact fun i hi => ⟨u,by simp,edgeU i hi⟩
  have edge : G.adj u v = true := by
    have pos : 0 < f u := by omega
    obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp pos
    obtain ⟨mem,adj⟩ := List.mem_filter.mp hw
    have posW : 0 < f w := List.length_pos_iff_exists_mem.mpr
      ⟨u,List.mem_filter.mpr ⟨List.mem_append_left L (perm.mem_iff.mp (by simp)),
        (G.adj_comm ..).trans adj⟩⟩
    rcases List.mem_append.mp mem with left|right
    · have h := perm.mem_iff.mpr left
      simp at h
      rcases h with rfl|rfl|rfl|rfl
      · omega
      · omega
      · simp at adj
      · exact adj
    · have atW := ((List.perm_cons_erase right).map f).sum_nat
      rw [List.map_cons,List.sum_cons] at atW
      omega
  apply sixth_bag [u,v] distinct (by simp [connected,edge]) edgeA edgeB
  intro i hi
  have sep := sees_pair (u:=u) (v:=v) (high i hi) (by simp at distinct hi ⊢; grind)
  rcases sep with e|e
  · exact ⟨u,by simp,e⟩
  · exact ⟨v,by simp,e⟩

/-- The two exceptional seven-core lists follow from the same cut. -/
theorem seven_cut_obstructions :
    (¬ Planaric [6,5,5,3,3,3,3]) ∧ (¬ Planaric [6,6,6,3,3,3,3,2]) := by
  constructor
  · rintro ⟨G,real,plane⟩
    apply seven_cut (G:=G) (x:=0) (y:=1) (z:=2) (D:=[3,4,5,6]) (L:=[])
      (by decide) rfl _ _ _ plane
    · intro i hi
      rw [real]
      exact (by decide : ∀ i : Fin 7, i ∈ [3,4,5,6] → [6,5,5,3,3,3,3][i] = 3) i hi
    · intro i hi
      rw [real]
      exact (by decide : ∀ i : Fin 7, i ∈ [0,1,2] → 7 ≤ [6,5,5,3,3,3,3][i]+2) i hi
    · unfold Realizes at real
      simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,real]
      decide
  · rintro ⟨G,real,plane⟩
    apply seven_cut (G:=G) (x:=0) (y:=1) (z:=2) (D:=[3,4,5,6]) (L:=[7])
      (by decide) rfl _ _ _ plane
    · intro i hi
      rw [real]
      exact (by decide : ∀ i : Fin 8, i ∈ [3,4,5,6] → [6,6,6,3,3,3,3,2][i] = 3) i hi
    · intro i hi
      rw [real]
      exact (by decide : ∀ i : Fin 8, i ∈ [0,1,2] → 8 ≤ [6,6,6,3,3,3,3,2][i]+2) i hi
    · unfold Realizes at real
      simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,real]
      decide

#print axioms seven_cut
#print axioms seven_cut_obstructions
end HalfBound.Strict
