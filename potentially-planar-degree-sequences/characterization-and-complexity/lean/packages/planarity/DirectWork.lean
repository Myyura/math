import DirectTree
import DirectCut

/-! The local comparison model charges a polynomial fee per candidate
separator generated, including candidates skipped by an early success.
The two estimates use the same actual recursive call trace. -/
namespace Recognition.DirectWork

/-- Number of generated short sublists over all recursive regions. -/
def tests (edge : Nat → Nat → Bool) (xs : List Nat) :=
  ((DirectTree.calls (DirectCut.find edge) xs).flatMap DirectCut.candidates).length

/-- Charge for enumeration, component computation and the tree traversal.
For a region on at most m labels there are at most m² arcs and the
component table has at most m² entries. Its queries and updates, all
child counts and the scans for grouping labels are charged within
(m+1)^12 accesses per generated candidate. One extra fee covers setup. -/
def work (edge : Nat → Nat → Bool) (xs : List Nat) :=
  (tests edge xs + 1) * (xs.length+1)^12

theorem regions (edge : Nat → Nat → Bool) {xs : List Nat} (nd : xs.Nodup) :
    (DirectTree.calls (DirectCut.find edge) xs).length ≤ xs.length :=
  DirectTree.calls_linear (edge:=edge) (fun _ h => DirectCut.find_spec h)
    DirectCut.find_nonempty nd

private theorem sqrt_mono {m n : Nat} (h : m ≤ n) : m.sqrt ≤ n.sqrt := by
  apply Nat.le_of_not_lt
  intro bad
  have := Nat.mul_le_mul bad bad
  have := Nat.sqrt_le m
  have := Nat.lt_succ_sqrt n
  omega

private theorem count_by {xs : List Nat} (nd : xs.Nodup) (edge : Nat → Nat → Bool) (lim : Nat)
    (max : ∀ ys : List Nat, ys.length ≤ xs.length → (DirectCut.candidates ys).length ≤ lim) :
    tests edge xs ≤ xs.length * lim := by
  have each (L : List (List Nat)) (small : ∀ ys ∈ L, ys.length ≤ xs.length) :
      (L.flatMap DirectCut.candidates).length ≤ L.length * lim := by
    induction L with
    | nil => simp
    | cons y L ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ lim]
      exact Nat.add_le_add (max y (small y List.mem_cons_self))
        (ih fun ys h => small ys (List.mem_cons_of_mem _ h))
  exact Nat.le_trans (each _ fun _ h => DirectTree.calls_size h)
    (Nat.mul_le_mul_right _ (regions edge nd))

theorem tests_sharp (edge : Nat → Nat → Bool) {xs : List Nat} (nd : xs.Nodup) :
    tests edge xs ≤ xs.length * (xs.length+1)^((64*xs.length).sqrt) := by
  apply count_by nd
  intro ys le
  apply Nat.le_trans (DirectCut.count ys)
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ le) _)
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (sqrt_mono (Nat.mul_le_mul_left 64 le))

theorem tests_exp (edge : Nat → Nat → Bool) {xs : List Nat} (nd : xs.Nodup) :
    tests edge xs ≤ xs.length * 2^xs.length := by
  apply count_by nd
  intro ys le
  exact Nat.le_trans (DirectCut.count_exp ys) (Nat.pow_le_pow_right (by decide) le)

private theorem work_of_tests {xs : List Nat} {edge : Nat → Nat → Bool} {lim : Nat}
    (pos : 1 ≤ lim) (test : tests edge xs ≤ xs.length * lim) :
    work edge xs ≤ lim * (xs.length+1)^13 := by
  unfold work
  rw [show 13=1+12 from rfl,Nat.pow_add,Nat.pow_one,←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_succ,Nat.mul_comm lim]
  exact Nat.add_le_add test pos

theorem sharp (edge : Nat → Nat → Bool) {xs : List Nat} (nd : xs.Nodup) :
    work edge xs ≤ (xs.length+1)^((64*xs.length).sqrt+13) := by
  rw [Nat.pow_add]
  exact work_of_tests (Nat.one_le_pow _ _ (Nat.succ_pos _)) (tests_sharp edge nd)

theorem exponential (edge : Nat → Nat → Bool) {xs : List Nat} (nd : xs.Nodup) :
    work edge xs ≤ 2^xs.length * (xs.length+1)^13 :=
  work_of_tests Nat.one_le_two_pow (tests_exp edge nd)

theorem single_exponential (edge : Nat → Nat → Bool) {xs : List Nat} (nd : xs.Nodup) :
    work edge xs ≤ 2^(16*(xs.length+1)) := by
  apply Nat.le_trans (exponential edge nd)
  have small : xs.length+1 ≤ 2^xs.length := Nat.lt_two_pow_self
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 13))
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Recognition.DirectWork
