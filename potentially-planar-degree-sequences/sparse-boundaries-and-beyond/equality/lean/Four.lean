import Chain
import SparseBoundary.BranchDegree

/-!
# Four twos for every even list of threes, fours and fives

Reserve the pairs of threes and fours until the end. A single chain
produces all the fives, including when only one of them is needed.
-/
namespace HalfBound.Strict
open SparseBoundary SparseBoundary.Graph
open private Marked Marked.next Marked.close row_head from Chain

/-- In both graphs vertices 0 and 1 form the marked cubic edge.
The first graph is the diamond, the second the cone with apex 2 on
the path 3, 0, 1, 4. -/
private theorem start_four {b : ℕ} (small : b ≤ 1) :
    Marked (List.replicate b 4 ++ [2,2]) := by
  rcases show b=0 ∨ b=1 by omega with rfl|rfl
  · let G : Graph 4 := ⟨31⟩
    refine ⟨4,G,0,(0 : Fin 3).succ,
      planar_of_five_with_three G (by decide) (by decide),by decide,?_⟩
    intro k
    rw [row_head (K:=G) (n:=2) (r:=3) (by decide) (by decide)]
    apply List.Perm.cons
    apply List.Perm.cons
    decide +kernel
  · let G : Graph 5 := ⟨431⟩
    refine ⟨5,G,0,(0 : Fin 4).succ,
      planar_of_five_with_three G (by decide) (by decide),by decide,?_⟩
    intro k
    rw [row_head (K:=G) (n:=3) (r:=3) (by decide) (by decide)]
    apply List.Perm.cons
    apply List.Perm.cons
    decide +kernel

private theorem grow_four {b : ℕ} (small : b ≤ 1) (j : ℕ) :
    Marked (List.replicate (2*j) 5 ++ (List.replicate b 4 ++ [2,2])) := by
  induction j with
  | zero => exact start_four small
  | succ j ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ]
    exact Marked.next ih

/-- At most one three and at most one four remain. If there are no
fives, subdivide one triangle edge or attach a second triangle.
Otherwise close the chain with two parallel paths or one triangle. -/
private theorem four_core {a b c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (even : (a+c)%2=0) :
    Planaric (List.replicate 4 2 ++ (List.replicate a 3 ++
      (List.replicate b 4 ++ List.replicate c 5))) := by
  by_cases zero : c=0
  · have tri : Planaric [2,2,2] :=
      ⟨⟨7⟩,by unfold Realizes; decide,planar_of_five_with_three _ (by decide) (by decide)⟩
    have : a=0 := by omega
    subst a c
    rcases show b=0 ∨ b=1 by omega with rfl|rfl
    · exact planaric_add_two tri ⟨2,by simp,by decide⟩
    · exact (planaric_perm (by decide : [4,2,2,2,2].Perm [2,2,2,2,4])).mp
        (planaric_petal tri)
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · let j := (c-2)/2
    have form : c=2*j+2 := by unfold j; omega
    rw [form,List.replicate_succ,List.replicate_succ]
    have last := Marked.close (grow_four hb j) (g:=5) (by decide)
    apply (planaric_perm _).mp last
    apply Multiset.coe_eq_coe.mp
    simp only [List.replicate_succ,List.replicate_zero,List.nil_append,
      ←Multiset.coe_add,←Multiset.cons_coe,←Multiset.singleton_add,Multiset.coe_nil,add_zero]
    ac_rfl
  · let j := c/2
    have form : c=2*j+1 := by unfold j; omega
    rw [form,List.replicate_succ]
    have last := Marked.close (grow_four hb j) (g:=3) (by decide)
    have petal := planaric_petal (a:=3) (d:=3::(List.replicate (2*j) 5 ++
      (List.replicate b 4 ++ [2,2]))) last
    apply (planaric_perm _).mp petal
    apply Multiset.coe_eq_coe.mp
    simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,
      ←Multiset.coe_add,←Multiset.cons_coe,←Multiset.singleton_add,Multiset.coe_nil,add_zero]
    ac_rfl

/-- The pairs of threes cost no extra twos: subdivide an edge just
before each insertion. The pairs of fours preserve the budget directly. -/
theorem four_twos (a b c : ℕ) (even : (a+c)%2=0) :
    Planaric (List.replicate 4 2 ++ List.replicate a 3 ++
              List.replicate b 4 ++ List.replicate c 5) := by
  simp only [List.append_assoc]
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : 2 ≤ a
    · have old := ih (a-2) (by omega) (by omega)
      have pad := planaric_add_two old ⟨2,by simp,by decide⟩
      conv => rhs; rhs; lhs; rw [show a=a-2+2 by omega,List.replicate_succ,List.replicate_succ]
      exact restore_equal_pair (s:=5) (g:=3) (by decide) (by decide) pad
    clear ih
    induction b using Nat.strong_induction_on with
    | h b ihb =>
      by_cases hb : 2 ≤ b
      · have old := ihb (b-2) (by omega)
        have next := restore_equal_pair (s:=4) (g:=4) (by decide) (by decide) old
        conv => rhs; rhs; rhs; lhs; rw [show b=b-2+2 by omega,List.replicate_succ,List.replicate_succ]
        apply (planaric_perm _).mp next
        apply Multiset.coe_eq_coe.mp
        simp only [show 4+4-4=4 by rfl,←Multiset.coe_add,←Multiset.cons_coe,←Multiset.singleton_add]
        ac_rfl
      exact four_core (by omega) (by omega) even

/-- The same construction in any order, with any surplus twos. -/
theorem four_list {d : List ℕ} {t : ℕ} (ht : 4 ≤ t)
    (low : ∀ i ∈ d, 3 ≤ i ∧ i ≤ 5) (even : d.sum%2=0) :
    Planaric (List.replicate t 2 ++ d) := by
  have perm : (List.replicate (d.count 3) 3 ++ List.replicate (d.count 4) 4 ++
      List.replicate (d.count 5) 5).Perm d := by
    apply List.perm_iff_count.mpr
    intro i
    by_cases mem : i ∈ d
    · have hi := low i mem
      rcases show i=3 ∨ i=4 ∨ i=5 by omega with rfl|rfl|rfl <;>
        simp [List.count_replicate]
    · simp only [List.count_append,List.count_replicate,beq_iff_eq,
        List.count_eq_zero.mpr mem]
      split_ifs <;> subst_vars <;> simp_all [List.count_eq_zero]
  have mass := perm.sum_nat
  simp only [List.sum_append,List.sum_replicate_nat] at mass
  have p := four_twos (d.count 3) (d.count 4) (d.count 5) (by omega)
  have q := (planaric_perm (perm.append_left (List.replicate 4 2))).mp
    (by simpa only [List.append_assoc] using p)
  have ext := planaric_add_twos q ⟨2,by simp,by decide⟩ (t-4)
  rw [←List.append_assoc,←List.replicate_add,Nat.sub_add_cancel ht] at ext
  exact ext

/-- Two fives alone rule out every smaller uniform budget. -/
theorem four_twos_iff (t : ℕ) :
    (∀ d : List ℕ, (∀ i ∈ d, 3 ≤ i ∧ i ≤ 5) → d.sum%2=0 →
      Planaric (List.replicate t 2 ++ d)) ↔ 4 ≤ t := by
  constructor
  · intro h
    have deg := graphic_degree_lt (planaric_graphic (h [5,5] (by decide) (by decide)))
      5 (by simp)
    simp at deg
    omega
  · exact fun ht _ => four_list ht

#print axioms four_twos
#print axioms four_twos_iff
end HalfBound.Strict
