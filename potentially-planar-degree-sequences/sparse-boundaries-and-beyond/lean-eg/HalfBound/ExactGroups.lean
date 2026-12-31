import HalfBound.ExactGroupsRuntime
import HalfBound.ExactStream
import HalfBound.ExactAlloc

/-!
# Verification by grouped low multiplicities

A key determines the order, the count of fours and the paired counts
of threes and fives. The two remainders specify one of four branches.
For every admissible input its sorted high entries follow an actual
path of the verified traversal in that branch, irrespective of how
the external witness data were obtained.
-/
namespace HalfBound.StackCert
open SparseBoundary

private theorem visit {α : Type} {f : ℕ → α → Option ℕ} {xs : List α} {i j : ℕ}
    (ok : xs.foldlM f i = some j) :
    ∀ x ∈ xs, ∃ a b, f a x = some b := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases e : f i x with
    | none => simp [e] at ok
    | some t =>
      rw [e] at ok
      intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · exact ⟨i,t,e⟩
      · exact ih ok a mem

private theorem high_bounds (d : List ℕ) (cap : ℕ) (lo : ∀ x ∈ d, 6 ≤ x)
    (hi : ∀ x ∈ d, x ≤ cap) :
    6*d.length ≤ d.sum ∧ d.sum ≤ cap*d.length := by
  induction d with
  | nil => simp
  | cons x d ih =>
    have h := ih (fun _ hx => lo _ (List.mem_cons_of_mem _ hx))
      (fun _ hx => hi _ (List.mem_cons_of_mem _ hx))
    have := lo x (by simp)
    have := hi x (by simp)
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

theorem walkHigh_sound {read : ℕ → ℕ × Code} {tail rev h : List ℕ}
    {n s cap i j : ℕ} (ok : walkHigh read tail n s cap rev i = some j)
    (len : h.length=n) (sum : h.sum=s) (low : ∀ x ∈ h, 6 ≤ x)
    (high : ∀ x ∈ h, x ≤ cap) (order : h.Pairwise (· ≥ ·)) :
    ∃ c, verify (rev.reverse ++ h ++ tail) c = true := by
  induction h generalizing n s cap rev i j with
  | nil =>
    subst n s
    simp only [List.length_nil,List.sum_nil,walkHigh,ite_true] at ok
    rw [List.append_nil]
    cases e : read i with
    | mk t c =>
      refine ⟨c,?_⟩
      by_cases pass : verify (rev.reverse ++ tail) c = true
      · exact pass
      · simp [e,pass] at ok
  | cons d xs ih =>
    subst n
    simp only [List.length_cons,walkHigh] at ok
    have dl := low d (by simp)
    have du := high d (by simp)
    have lo : ∀ x ∈ xs, 6 ≤ x := fun _ hx => low _ (List.mem_cons_of_mem _ hx)
    obtain ⟨hi,sorted⟩ := List.pairwise_cons.mp order
    obtain ⟨lb,ub⟩ := high_bounds xs d lo hi
    rw [List.sum_cons] at sum
    have avg : (s+xs.length)/(xs.length+1) ≤ d := by
      rw [Nat.div_le_iff_le_mul (by omega),Nat.mul_succ]
      omega
    let upper := min cap (s-6*xs.length)
    let lower := max 6 ((s+xs.length)/(xs.length+1))
    have rng : d ≤ upper ∧ lower ≤ d := by unfold upper lower; omega
    have ix : upper-d ∈ List.range (upper+1-lower) := List.mem_range.mpr (by omega)
    obtain ⟨a,b,step⟩ := visit ok (upper-d) ix
    change walkHigh read tail xs.length (s-(upper-(upper-d))) (upper-(upper-d))
      ((upper-(upper-d))::rev) a = some b at step
    rw [show upper-(upper-d)=d by omega] at step
    have ans := ih step rfl (by omega) lo hi sorted
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ans

private theorem parity_mem (a c : ℕ) : (a%2,c%2) ∈ parities := by
  simp only [parities,List.mem_cons,Prod.mk.injEq,List.not_mem_nil]
  omega

private theorem select {buf : ByteArray} {h : List ℕ} {i j : ℕ}
    (ok : groupStep buf i (keyOf h) = some j)
    (counts : h.count 3+h.count 4+h.count 5 ≤ h.length) :
    ∃ a b, familyStep buf h.length (h.count 3) (h.count 4) (h.count 5) a = some b := by
  simp only [groupStep,keyOf] at ok
  obtain ⟨a,b,step⟩ := visit ok _ (parity_mem (h.count 3) (h.count 5))
  refine ⟨a,b,?_⟩
  simp only at step
  rw [show h.length-h.count 4-2*(h.count 3/2)-2*(h.count 5/2)+2*(h.count 3/2)+
        h.count 4+2*(h.count 5/2)=h.length by omega,
      Nat.div_add_mod, Nat.div_add_mod] at step
  exact step

def GroupsCovered (keys : List Key) : Prop :=
  ∀ {h : List ℕ}, 8 ≤ h.length → (∀ x ∈ h, 3 ≤ x) → h.sum+12=6*h.length →
    Graphic h → keyOf h ∈ keys → T h ≤ (h.length-4)/2

theorem GroupsCovered.append {a b : List Key} (x : GroupsCovered a) (y : GroupsCovered b) :
    GroupsCovered (a++b) := by
  intro h hp core sum hg key
  exact (List.mem_append.mp key).elim (x hp core sum hg) (y hp core sum hg)

theorem groups_of_verify {keys : List Key} {txt : String}
    (pass : verifyGroups keys txt = true) : GroupsCovered keys := by
  intro h hp core sum hg key
  have run : keys.foldlM (groupStep txt.toUTF8) 0 = some txt.toUTF8.size := eq_of_beq pass
  obtain ⟨i,j,ok⟩ := visit run _ key
  obtain ⟨size,volume⟩ := ExactAlloc.decompose_stats h core sum
  have counts : h.count 3+h.count 4+h.count 5 ≤ h.length := by omega
  obtain ⟨a,b,branch⟩ := select ok counts
  have lowSum : 3*h.count 3+4*h.count 4+5*h.count 5+12 ≤ 6*h.length := by omega
  rw [familyStep,ite_eq_left ⟨counts,lowSum⟩] at branch
  obtain ⟨d,perm,sorted⟩ := ExactAlloc.reorder (ExactAlloc.highs h)
  have bounds : ∀ x ∈ d, 6 ≤ x ∧ x ≤ h.length-1 := by
    intro x hx
    obtain ⟨mem,high⟩ := List.mem_filter.mp (perm.mem_iff.mp hx)
    have cap := graphic_degree_lt hg x mem
    exact ⟨of_decide_eq_true high,by omega⟩
  have dlen := perm.length_eq
  have dsum := perm.sum_nat
  obtain ⟨c,check⟩ := walkHigh_sound (h:=d) branch (by omega) (by omega)
    (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2) sorted
  simp only [List.reverse_nil,List.nil_append] at check
  have order : h.Perm (d ++ lowTail (h.count 3) (h.count 4) (h.count 5)) := by
    apply Multiset.coe_eq_coe.mp
    rw [ExactAlloc.decompose h core,← Multiset.coe_eq_coe.mpr perm]
    simp only [extrasD,lowTail,← Multiset.coe_add,Multiset.coe_replicate,
      Multiset.replicate_zero,add_zero]
    ac_rfl
  obtain ⟨t,cap,pl⟩ := sound check
  rw [← order.length_eq] at cap
  have target := (planaric_perm (order.append_right (List.replicate t 2))).mpr pl
  exact Nat.le_trans ((append_iff hp core sum hg t).mp target) cap

end HalfBound.StackCert

