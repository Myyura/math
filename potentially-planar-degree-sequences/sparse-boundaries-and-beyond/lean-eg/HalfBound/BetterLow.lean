import HalfBound.LowRemainder
import SparseBoundary.GraphPetals
import SparseBoundary.GraphSeries
import SparseBoundary.GraphPairInsertion

/-! Four twos suffice for every even low-degree remainder. The only
post-icosahedral residues above the second boundary have ten more fives
than threes. They come from a pentagonal antiprism and an icosahedron. -/

namespace HalfBound
open SparseBoundary Graph ErdosGallai
open private ico rows from HalfBound.LowIcosa
open private sum_high tail_low from HalfBound.LowRemainder

set_option maxRecDepth 131072
set_option maxHeartbeats 0

/-- The pentagonal rims, in cyclic order, are 0,4,3,2,1 and 5,7,8,9,6.
Add the diagonals 03 and 58, then fill the six deficits in pairs. -/
private theorem antiprism :
    Planaric (List.replicate 3 2 ++ List.replicate 10 5) := by
  let H : Graph 10 := ⟨0x146ac711c66d⟩
  let E : List (Fin 10 × Fin 10) := [(4,7),(2,1),(9,6)]
  have p : (⟨0x166ac711c66f⟩ : Graph 10).Planar :=
    ContractionLayer10.known _ (Array.getElem_mem (xs := ContractionLayer10.graphs)
      (i := 0) (by decide))
  have hp : H.Planar := planar_subgraph_map p id (fun _ _ h => h) (by decide +kernel)
  have deg : List.ofFn (fun i => H.degree i + increments E i) =
      List.replicate 10 5 := by decide +kernel
  rw [← deg]
  exact expanded_planaric hp E (by decide +kernel)

/-- Delete 01 and 05 from the face 015 and add a two-edge path
parallel to 15. Vertex zero is the unique vertex of degree three. -/
private theorem modified_icosa :
    Planaric (List.replicate 3 2 ++ 3 :: List.replicate 11 5) := by
  let H : Graph 12 := ⟨0x1f003f31989930a64⟩
  let E : List (Fin 12 × Fin 12) := [(1,5)]
  have p : ico.Planar :=
    planar_of_step_check (rows := rows) (by decide) ContractionLayer11.known (by decide +kernel)
  have hp : H.Planar := planar_subgraph_map p id (fun _ _ h => h) (by decide +kernel)
  have deg : List.ofFn (fun i => H.degree i + increments E i) =
      3 :: List.replicate 11 5 := by decide +kernel
  have h := expanded_planaric hp E (by decide +kernel)
  rw [deg] at h
  exact planaric_add_twos h ⟨2,by simp [E],by decide⟩ 2

/-- With three twos at hand, the fourth either subdivides an edge or
pays for a single four. All further fours can be inserted in pairs. -/
private theorem all_fours {d : List ℕ}
    (p : Planaric (List.replicate 3 2 ++ d)) (b : ℕ) :
    Planaric (List.replicate 4 2 ++ (List.replicate b 4 ++ d)) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    match b with
    | 0 => exact planaric_add_two p ⟨2, by simp, by decide⟩
    | 1 =>
      apply (planaric_perm (List.perm_middle (l₁ := List.replicate 4 2)
        (l₂ := d) (a := 4))).mpr
      exact planaric_petal (a := 2) (d := 2 :: 2 :: d) p
    | b+2 =>
      exact restore_equal_pair (s := 4) (g := 4) (by decide) (by decide)
        (ih b (by omega))

private theorem sum_low (xs : List ℕ) (h : ∀ x ∈ xs, 2 ≤ x) :
    2 * xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    simp only [List.sum_cons, List.length_cons]; omega

/-- For the small orders the ordinary bound 5k on the first k terms
is strengthened by subtracting the minimum possible tail from the sum. -/
private theorem graphic_four_twos {d : List ℕ} (size : 4 ≤ d.length)
    (range : ∀ x ∈ d, 2 ≤ x ∧ x ≤ 5) (even : d.sum % 2 = 0)
    (excess : d.sum + 12 ≤ 5 * d.length) : Graphic d := by
  by_cases big : 8 ≤ d.length
  · exact graphic_two_to_five big range even
  let le := fun x y : ℕ => decide (x ≥ y)
  let s := d.mergeSort le
  have perm : s.Perm d := List.mergeSort_perm ..
  have sorted : s.Pairwise (· ≥ ·) := by
    simpa [s,le] using List.pairwise_mergeSort (le:=le) (by simp [le]; omega)
      (by simp [le]; omega) d
  apply (graphic_perm perm).mp
  apply graphic_of_eg sorted
  refine ⟨by rw [perm.sum_nat, even], ?_⟩
  intro j hj
  have h := sum_high (s.take j) fun x hx =>
    (range x (perm.mem_iff.mp (List.mem_of_mem_take hx))).2
  have low : ∀ x ∈ s.drop j, 2 ≤ x := fun x hx =>
    (range x (perm.mem_iff.mp (List.mem_of_mem_drop hx))).1
  have l := tail_low (s.drop j) low j
  have w := sum_low (s.drop j) low
  have u : (s.take j).sum + (s.drop j).sum = d.sum := by
    rw [← List.sum_append, List.take_append_drop, perm.sum_nat]
  rw [List.length_take, Nat.min_eq_left hj] at h
  rw [List.length_drop] at l w
  have hs := perm.length_eq
  refine le_trans ?_ (Nat.add_le_add_left l _)
  have sm : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  have short : d.length=4 ∨ d.length=5 ∨ d.length=6 ∨ d.length=7 := by omega
  rcases sm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at h ⊢ <;>
    rcases short with q|q|q|q <;> omega


private theorem four_small (a b c : ℕ) (hc : c < 12) (even : (a+c)%2=0) :
    Planaric (List.replicate 4 2 ++ List.replicate a 3 ++
              List.replicate b 4 ++ List.replicate c 5) := by
  by_cases many : a+8 < c
  · have cases : (a=0 ∧ c=10) ∨ (a=1 ∧ c=11) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [List.append_assoc] using all_fours antiprism b
    · rw [List.append_assoc,List.append_assoc]
      have perm := List.perm_middle (l₁ := List.replicate b 4) (l₂ := List.replicate 11 5)
        (a := 3)
      exact (planaric_perm (perm.append_left (List.replicate 4 2))).mp
        (all_fours modified_icosa b)
  let d := List.replicate 4 2 ++ List.replicate a 3 ++
           List.replicate b 4 ++ List.replicate c 5
  have len : 4 ≤ d.length := by simp [d]
  have r : ∀ x ∈ d, 2 ≤ x ∧ x ≤ 5 := by
    intro x hx
    simp only [d,List.mem_append,List.mem_replicate] at hx
    omega
  have gr := graphic_four_twos len r (by simp [d]; omega) (by simp [d]; omega)
  have size : d ≠ [] := List.length_pos_iff.mp (by omega)
  have pos : ∀ x ∈ d, 1 ≤ x := fun x hx => by have := r x hx; omega
  have zero : d.count 1 = 0 := List.count_eq_zero.mpr fun hv => by have := r 1 hv; omega
  by_cases eq : c=a+8
  · exact upper_eight_core d pos gr (by rw [zero]; simp [d]; omega)
      (by simp [d,highCount,List.countP_replicate]; omega)
  · apply (first_boundary d size pos gr (by rw [zero]; simp [d]; omega)).mpr
    intro p
    have e := p.count_eq 2
    simp [d,lowerException,List.count_replicate] at e

/-- Every multiset of threes, fours and fives with even sum is
planaric after adjoining any number of twos from four onwards. -/
theorem better_low (t a b c : ℕ) (ht : 4 ≤ t) (even : (a+c)%2=0) :
    Planaric (List.replicate t 2 ++ List.replicate a 3 ++
              List.replicate b 4 ++ List.replicate c 5) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases small : c < 12
    · have h := planaric_add_twos (four_small a b c small even)
        ⟨2,by simp,by decide⟩ (t-4)
      rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.replicate_add, Nat.sub_add_cancel ht] at h
      exact h
    · have h := planaric_append (ih (c-12) (by omega) (by omega)) icosa
      rw [List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel (by omega)] at h
      exact h

/-- The uniform threshold is attained by two fives. -/
theorem better_low_iff (t : ℕ) :
    (∀ a b c : ℕ, (a+c)%2=0 →
      Planaric (List.replicate t 2 ++ List.replicate a 3 ++
                List.replicate b 4 ++ List.replicate c 5)) ↔ 4 ≤ t := by
  constructor
  · intro h
    have deg := graphic_degree_lt (planaric_graphic (h 0 0 2 (by decide))) 5 (by simp)
    simp at deg
    omega
  · intro ht a b c even
    exact better_low t a b c ht even

end HalfBound
