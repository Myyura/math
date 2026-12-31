import HalfBound.ExactCentre
import HalfBound.ExactPeak
import HalfBound.ExactWitness
import HalfBound.ExactAllocSmall

/-!
# Sharp maximum and equality cases at every order at least 235

The proof uses graph-realization witnesses, including at the threshold.
There is no oracle or finite-table hypothesis. The minimum is the same
infimum over planaric lists, and the maximum is the supremum of the
admissible minimum budgets used in the earlier development.
-/
namespace HalfBound
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Extremal
open PlanarDegreeSequences.Spectrum

theorem strip_upper {h : List ℕ} {t : Multiset ℕ} {s : Slots} {x y : ℕ}
    (p : FlexPack t s ∨ SevenPack t s)
    (decomp : (h : Multiset ℕ) = t + extrasD (2*x) (h.count 4) (2*y) 0)
    (cost : units s = 3*x+h.count 4+y)
    (room : s.length+y ≤ x+1) (cover : s.length ≤ x) :
    T h ≤ x := by
  have sp := strip_pack cost room (.inl cover)
  have eq : (↑(List.replicate x 2 ++ h : List ℕ) : Multiset ℕ) =
      t + extrasD (2*x) (h.count 4) (2*y) x := by
    rw [← Multiset.coe_add,Multiset.coe_replicate,decomp]
    simp only [extrasD,Multiset.replicate_zero,add_zero]
    ac_rfl
  have pl : Planaric (List.replicate x 2 ++ h) := by
    rcases p with f | g
    · exact f.realize mixed_patches sp _ eq
    · exact g.realize sp _ eq
  unfold T
  apply Nat.sInf_le (s:={q : ℕ | Budget.Feasible h 0 q})
  change Budget.Feasible h 0 x
  simpa [Budget.Feasible] using pl

/-- At or above the proposed threshold at most five positions remain
after removing all pairs of threes. -/
theorem exact_narrow {h : List ℕ} (hp : 235 ≤ h.length)
    (low : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (atleast : (h.length-4)/2 ≤ T h) :
    h.length ≤ 2*(h.count 3/2)+5 := by
  have few := exact_many_three (by omega) low sum hg atleast
  have z := (exact_peak_strong (by omega) low sum hg atleast).2
  obtain ⟨t,s,x,y,base,dec,u,hx,_,vol,len,_,count,high,xc,_⟩ :=
    exact_allocate_general hp low sum hg few
  have upper := strip_upper (.inl base.flex) dec u (by omega) (by omega)
  omega

/-- The threshold implication determines both the upper bound and all
the equality cases. Permutation makes the statement independent of order. -/
theorem exact_rigidity {h : List ℕ} (hp : 235 ≤ h.length)
    (low : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (atleast : (h.length-4)/2 ≤ T h) :
    h.Perm (symmetric h.length) ∨ (h.length%2=1 ∧ h.Perm (oddSecond h.length)) := by
  have close := exact_narrow hp low sum hg atleast
  rcases exact_small_allocate_general hp low sum hg close with
    first | ⟨odd,other⟩ | ⟨t,s,x,y,base,len,u,dec,hx,hy,strict⟩
  · exact .inl first
  · right
    refine ⟨odd,?_⟩
    rwa [oddSecond_core (by omega) odd]
  · have upper := strip_upper base dec u (by omega) (by omega)
    omega

theorem witness_value {h : List ℕ} (hp : 8 ≤ h.length)
    (caseH : h.Perm (symmetric h.length) ∨
       (h.length%2=1 ∧ h.Perm (oddSecond h.length))) :
    T h = (h.length-4)/2 := by
  rcases caseH with e | ⟨odd,e⟩
  · exact (T_perm e).trans (T_symmetric hp)
  · exact (T_perm e).trans (T_oddSecond hp odd)

/-- Direct graph statement, without mentioning the maximum. -/
theorem exact_graph_large {h : List ℕ} (hp : 235 ≤ h.length)
    (low : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    Planaric (h ++ List.replicate ((h.length-4)/2) 2) := by
  apply (append_iff (by omega) low sum hg _).mpr
  by_contra! bad
  have := witness_value (by omega) (exact_rigidity hp low sum hg (by omega))
  omega

/-- The sharp maximum, with the three-pole witness attaining it. -/
theorem exact_maximum_large {p : ℕ} (hp : 235 ≤ p) :
    IsGreatest (budgets p) ((p-4)/2) ∧ M p = (p-4)/2 ∧ T (symmetric p) = M p := by
  obtain ⟨gr,lower,_⟩ := extremal (by omega : 8 ≤ p)
  have up : M p ≤ (p-4)/2 := by
    obtain ⟨h,l,lo,s,g,m⟩ := gr.1
    subst p
    have pl := exact_graph_large hp lo s g
    rw [← T_of_minimum m]
    exact (append_iff (by omega) lo s g _).mp pl
  have e := Nat.le_antisymm up lower
  exact ⟨e ▸ gr, e, (T_symmetric (by omega)).trans e.symm⟩

/-- Exactly one class at even orders and two at odd orders. The witnesses
are admissible and inequivalent by symmetric_witness, oddSecond_witness
and oddSecond_distinct. -/
theorem exact_equality_large {h : List ℕ} (hp : 235 ≤ h.length)
    (low : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    T h = M h.length ↔
      h.Perm (symmetric h.length) ∨ (h.length%2=1 ∧ h.Perm (oddSecond h.length)) := by
  rw [(exact_maximum_large hp).2.1]
  exact ⟨fun e => exact_rigidity hp low sum hg e.ge, witness_value (by omega)⟩

end HalfBound
