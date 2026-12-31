import RowResult
import Mathlib.Data.Nat.Choose.Central

/-! At a single layer of the interval rule, the same unused input can occur
with exponentially many different rows, all admitting completions. This
counts literal ordered rows, not equivalence classes under continuation. -/
namespace Recognition.BoundaryOrders
open RowRule

/-- A segment of a numerical trace, always selecting exactly k neighbours. -/
inductive Steps (k : Nat) : List Nat → List Nat → List Nat → Prop where
  | nil (r) : Steps k r [] r
  | cons {r x ds t} (m : NumericalMove r x) :
      (m.first ++ m.middle ++ m.last).length = k →
      Steps k m.next ds t → Steps k r (x :: ds) t

theorem Steps.trace {k r ds t} (steps : Steps k r ds t) {xs} (h : NumericalTrace xs r) :
    NumericalTrace (xs ++ ds) t := by
  induction steps generalizing xs with
  | nil => simpa using h
  | cons m _ _ ih => simpa using ih (h.advance m)

private theorem keep {r : List Nat} (pos : ∀ x ∈ r, 0 < x) :
    r.filter (fun x => 0 < x) = r :=
  List.filter_eq_self.mpr (fun x hx => decide_eq_true (pos x hx))

/-- With empty neighbourhoods one can append each prescribed degree in order. -/
private theorem extend {r ds : List Nat} (hr : ∀ x ∈ r, 0 < x) (hd : ∀ x ∈ ds, 0 < x) :
    Steps 0 r ds (r ++ ds) := by
  induction ds generalizing r with
  | nil => simpa using Steps.nil (k := 0) r
  | cons x ds ih =>
    let m : NumericalMove r x :=
      ⟨r, [], [], [], [], by simp, by simp, by simp, by simp, by simp⟩
    have pos : ∀ y ∈ r ++ [x], 0 < y := by
      intro y hy
      rcases List.mem_append.mp hy with a | b
      · exact hr _ a
      · have := List.mem_singleton.mp b
        exact this.symm ▸ hd x (.head _)
    have eq : m.next = r ++ [x] := by
      simpa [m, NumericalMove.next] using keep pos
    refine Steps.cons m rfl ?_
    rw [eq]
    simpa using ih pos fun y hy => hd _ (.tail _ hy)

theorem reachable {r : List Nat} (pos : ∀ x ∈ r, 0 < x) : Steps 0 [] r r := by
  simpa using extend (r := []) (by simp) pos

/-- Use one fresh leaf to remove a 1 or to turn a 2 into a 1. -/
theorem finish {r : List Nat} (h : ∀ x ∈ r, x = 1 ∨ x = 2) :
    Steps 1 r (List.replicate r.sum 1) [] := by
  induction r with
  | nil => simpa using Steps.nil (k := 1) []
  | cons x r ih =>
    have tail : ∀ y ∈ r, y = 1 ∨ y = 2 := fun y hy => h _ (.tail _ hy)
    have pos : ∀ y ∈ r, 0 < y := by
      intro y hy
      rcases tail y hy with rfl | rfl <;> decide
    have paid : Steps 1 (1 :: r) (1 :: List.replicate r.sum 1) [] := by
      let m : NumericalMove (1 :: r) 1 :=
        ⟨[], [1], [], [], r, rfl, by simp, by simp, by simp, by simp⟩
      have eq : m.next = r := by simp [m, NumericalMove.next, keep pos]
      refine Steps.cons m rfl ?_
      rw [eq]
      exact ih tail
    rcases h x (.head _) with rfl | rfl
    · simpa [List.sum_cons, Nat.add_comm, List.replicate_succ] using paid
    · let m : NumericalMove (2 :: r) 1 :=
        ⟨[], [2], [], [], r, rfl, by simp, by simp, by simp, by simp⟩
      have eq : m.next = 1 :: r := by simp [m, NumericalMove.next, keep pos]
      rw [List.sum_cons, Nat.add_comm, List.replicate_succ, List.replicate_succ]
      refine Steps.cons m rfl ?_
      rw [eq]
      exact paid

/-- The first a + b positions, before permutation. -/
def block (a b : Nat) := List.replicate a 2 ++ List.replicate b 1

/-- Pascal's recurrence counts distinct rows, even with repeated entries. -/
theorem all_orders (a b : Nat) :
    ∃ S : Finset (List Nat), S.card = (a + b).choose a ∧
      ∀ r, r ∈ S ↔ r.Perm (block a b) := by
  induction a generalizing b with
  | zero =>
    exact ⟨{List.replicate b 1}, by simp, by simp [block, List.perm_replicate]⟩
  | succ a ih =>
    induction b with
    | zero =>
      exact ⟨{List.replicate (a+1) 2}, by simp, by simp [block, List.perm_replicate]⟩
    | succ b jh =>
      obtain ⟨S, cs, ms⟩ := ih (b+1)
      obtain ⟨T, ct, mt⟩ := jh
      refine ⟨S.image (List.cons 2) ∪ T.image (List.cons 1), ?_, ?_⟩
      · have disj : Disjoint (S.image (List.cons 2)) (T.image (List.cons 1)) := by
          rw [Finset.disjoint_left]
          intro r hs ht
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs
          simp at ht
        rw [Finset.card_union_of_disjoint disj,
          Finset.card_image_of_injective _ List.cons_injective,
          Finset.card_image_of_injective _ List.cons_injective, cs, ct,
          show a + 1 + (b + 1) = a + (b + 1) + 1 by omega,
          show a + 1 + b = a + (b + 1) by omega]
        exact (Nat.choose_succ_succ _ _).symm
      · intro r
        cases r with
        | nil => simp [block, List.replicate_succ]
        | cons x xs =>
          have e : (block (a+1) (b+1)).erase 1 = block (a+1) b := by
            rw [block, List.erase_append_right _ (by simp)]
            simp [block, List.replicate_succ]
          have f : (block (a+1) (b+1)).erase 2 = block a (b+1) := by
            simp [block, List.replicate_succ]
          have g : x ∈ block (a+1) (b+1) ↔ x = 2 ∨ x = 1 := by simp [block]
          rw [List.cons_perm_iff_perm_erase, g]
          by_cases h2 : x = 2
          · subst x
            simp [f, ms]
          by_cases h1 : x = 1
          · subst x
            simp [e, mt]
          simp [h2, h1, Ne.symm h2, Ne.symm h1]

private theorem lower (q : Nat) : 2 ^ q ≤ Nat.centralBinom q := by
  induction q with
  | zero => simp
  | succ q ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ', ← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

/-- One fixed input (q twos and 4q ones), at one fixed layer. Each row can
be reached by k = 0 and cleared by k = 1 with the same list of 3q leaves.
The two segments concatenate in the interval rule of Theorem 2.1. -/
theorem exponential_orders (q : Nat) :
    (block q (4*q)).length = 5*q ∧
    ∃ S : Finset (List Nat), S.card = (2*q).choose q ∧
      2^q ≤ S.card ∧ S.card ≤ 4^q ∧
      (∀ r, r ∈ S ↔ r.Perm (block q q)) ∧
      ∀ r ∈ S, r.length = 2*q ∧
        (r ++ List.replicate (3*q) 1).Perm (block q (4*q)) ∧
        Steps 0 [] r r ∧ Steps 1 r (List.replicate (3*q) 1) [] ∧
        NumericalTrace r r ∧ NumericalTrace (r ++ List.replicate (3*q) 1) [] := by
  obtain ⟨S, card, mem⟩ := all_orders q q
  rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose] at card
  refine ⟨by simp [block]; omega, S, card, card.symm ▸ lower q,
    card.symm ▸ Nat.centralBinom_le_four_pow q, mem, ?_⟩
  intro r hr
  have perm := (mem r).mp hr
  have values : ∀ x ∈ r, x = 1 ∨ x = 2 := by
    intro x hx
    have h := perm.mem_iff.mp hx
    simp [block] at h
    tauto
  have mass : r.sum = 3*q := by
    rw [perm.sum_eq]
    simp [block, List.sum_replicate]
    omega
  have build := reachable (r := r) (by
    intro x hx
    rcases values x hx with rfl | rfl <;> decide)
  have pay := finish values
  rw [mass] at pay
  have trace : NumericalTrace r r := by simpa using build.trace .start
  refine ⟨?_, ?_, build, pay, trace, pay.trace trace⟩
  · simp [perm.length_eq, block, two_mul]
  · have split : block q (4*q) = block q q ++ List.replicate (3*q) 1 := by
      unfold block
      rw [show 4*q = q + 3*q by omega, List.replicate_add, List.append_assoc]
    rw [split]
    exact perm.append_right _

end Recognition.BoundaryOrders
