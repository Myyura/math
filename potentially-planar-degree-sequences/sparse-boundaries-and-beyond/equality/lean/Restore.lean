import HalfBound.ExactCompletion

/-! Inserting unused fours and a variant of edge substitution. -/
namespace HalfBound.Strict
open SparseBoundary PlanarDegreeSequences
open private all_fours from HalfBound.BetterLow
open private upper_of_completion from HalfBound.ExactCompletion

theorem restore {h : List ℕ} {s G : ℕ} {m : Multiset ℕ}
    (_hp : 16 ≤ h.length) (_lo : ∀ i ∈ h, 3 ≤ i) (_sum : h.sum+12=6*h.length)
    (budget : 4 ≤ G) (decomp : (h : Multiset ℕ)=m+Multiset.replicate s 4)
    (base : MPlan (Multiset.replicate (G-(if 0<s then 1 else 0)) 2 + m)) : T h ≤ G := by
  apply upper_of_completion
  rw [decomp]
  by_cases hs : s=0
  · simpa [hs] using base
  rw [ite_eq_left (by omega : 0<s), show G-1=3+(G-4) by omega,
      Multiset.replicate_add, add_assoc] at base
  let r := Multiset.replicate (G-4) 2 + m
  have start : Planaric (List.replicate 3 2 ++ r.toList) :=
    base.out (by rw [←Multiset.coe_add,Multiset.coe_replicate,Multiset.coe_toList])
  refine ⟨_,?_,all_fours start s⟩
  rw [←Multiset.coe_add,←Multiset.coe_add,Multiset.coe_toList,
      Multiset.coe_replicate,Multiset.coe_replicate,
      show Multiset.replicate G 2 = Multiset.replicate 4 2 + Multiset.replicate (G-4) 2 by
        rw [← Multiset.replicate_add]; congr 1; omega]
  unfold r
  ac_rfl

/-- Even numbers of remaining fours cost nothing. -/
theorem restore_even {h : List ℕ} {s G : ℕ} {m : Multiset ℕ}
    (budget : 2 ≤ G) (decomp : (h : Multiset ℕ)=m+Multiset.replicate s 4)
    (parity : s%2=0)
    (base : MPlan (Multiset.replicate G 2 + m)) : T h ≤ G := by
  have even (k : ℕ) : Planaric (List.replicate G 2 ++ (List.replicate (2*k) 4 ++ m.toList)) := by
    induction k with
    | zero =>
      apply base.out
      simp [←Multiset.coe_add,Multiset.coe_replicate]
    | succ k ih =>
      rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ]
      exact restore_equal_pair (g:=4) budget (by decide) ih
  apply upper_of_completion
  refine ⟨_,?_,even (s/2)⟩
  rw [←Multiset.coe_add,←Multiset.coe_add, Multiset.coe_replicate,Multiset.coe_replicate,
    Multiset.coe_toList,decomp,show 2*(s/2)=s by omega,add_comm m]

/-- Instead of splicing J into a two, subdivide one edge of J and
identify the new two with the designated two. This saves one two from
the original drawing and supplies an additional four. -/
theorem spliceFour {m j : Multiset ℕ} (g : MPlan (2 ::ₘ m)) (a : MPlan j)
    (pos : ∃ i ∈ j, 0 < i) : MPlan (4 ::ₘ (m+j)) := by
  have p : Planaric j.toList := a.out (Multiset.coe_toList j)
  have p2 := planaric_add_two p (by simpa using pos)
  refine ⟨_,?_,wedge g.head p2⟩
  change (2+2) ::ₘ (↑(m.toList++j.toList) : Multiset ℕ) = _
  rw [←Multiset.coe_add,Multiset.coe_toList,Multiset.coe_toList]
end HalfBound.Strict
#print axioms HalfBound.Strict.restore
#print axioms HalfBound.Strict.restore_even
#print axioms HalfBound.Strict.spliceFour
