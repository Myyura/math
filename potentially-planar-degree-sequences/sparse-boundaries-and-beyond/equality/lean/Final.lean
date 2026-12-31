import Finite
import Small
import Tie
import NarrowGraph
import Wide

/-! # The sharp maximum and all equality cases from order eight on -/
namespace HalfBound.Strict
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Extremal
open PlanarDegreeSequences.Spectrum

/-- At the threshold, the small-order check and the strict bound for
wide lists leave only the four named lists or a narrow list of order
at least ten. The narrow construction gives the two general families. -/
theorem rigidity {h : List ℕ} (hp : 8 ≤ h.length)
    (lo : ∀ i ∈ h, 3 ≤ i) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (peak : (h.length-4)/2 ≤ T h) :
    h.Perm (symmetric h.length) ∨
    (h.length%2=1 ∧ h.Perm (oddSecond h.length)) ∨
    (h.length=9 ∧ h.Perm [6,6,6,6,6,3,3,3,3]) := by
  have casesLeft : (h.length ≤ 9 ∧ ∃ d ∈ named, h.Perm d) ∨
      (10 ≤ h.length ∧ h.length ≤ 2*(h.count 3/2)+5) := by
    by_cases small : h.length ≤ 15
    · exact small_candidates hp small lo sum hg peak
    refine .inr ⟨by omega,?_⟩
    by_contra wide
    have strict := wide_strict (by omega) lo sum hg (by omega)
    omega
  rcases casesLeft with ⟨_,m⟩ | ⟨ten,close⟩
  · exact named_forms m
  rcases narrow_graph ten lo sum hg close with first | second | strict
  · exact .inl first
  · exact .inr (.inl second)
  · omega

/-- Each of the three displayed forms attains the threshold. -/
theorem value {h : List ℕ} (hp : 8 ≤ h.length)
    (forms : h.Perm (symmetric h.length) ∨
      (h.length%2=1 ∧ h.Perm (oddSecond h.length)) ∨
      (h.length=9 ∧ h.Perm [6,6,6,6,6,3,3,3,3])) :
    T h = (h.length-4)/2 := by
  rcases forms with e | ⟨odd,e⟩ | ⟨nine,e⟩
  · exact (T_perm e).trans (T_symmetric hp)
  · exact (T_perm e).trans (T_oddSecond hp odd)
  · rw [T_perm e,nine_tie,nine]

theorem threshold_upper {h : List ℕ} (hp : 8 ≤ h.length)
    (lo : ∀ i ∈ h, 3 ≤ i) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    T h ≤ (h.length-4)/2 := by
  by_contra! bad
  exact bad.ne (value hp (rigidity hp lo sum hg bad.le)).symm

theorem realization {h : List ℕ} (hp : 8 ≤ h.length)
    (lo : ∀ i ∈ h, 3 ≤ i) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    Planaric (h ++ List.replicate ((h.length-4)/2) 2) :=
  (append_iff hp lo sum hg _).mpr (threshold_upper hp lo sum hg)

/-- The symmetric list attains the largest minimum number of twos. -/
theorem maximum {p : ℕ} (hp : 8 ≤ p) :
    IsGreatest (budgets p) ((p-4)/2) ∧ M p = (p-4)/2 ∧ T (symmetric p) = M p := by
  obtain ⟨gr,lower,_⟩ := extremal hp
  have up : M p ≤ (p-4)/2 := by
    obtain ⟨h,l,lo,s,g,m⟩ := gr.1
    subst p
    rw [← T_of_minimum m]
    exact threshold_upper hp lo s g
  have e := Nat.le_antisymm up lower
  exact ⟨e ▸ gr, e, (T_symmetric hp).trans e.symm⟩

/-- One class at even orders, two at odd orders other than nine, and
one additional class at order nine. -/
theorem classification {h : List ℕ} (hp : 8 ≤ h.length)
    (lo : ∀ i ∈ h, 3 ≤ i) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    T h = M h.length ↔
      h.Perm (symmetric h.length) ∨
      (h.length%2=1 ∧ h.Perm (oddSecond h.length)) ∨
      (h.length=9 ∧ h.Perm [6,6,6,6,6,3,3,3,3]) := by
  rw [(maximum hp).2.1]
  exact ⟨fun e => rigidity hp lo sum hg e.ge, value hp⟩

theorem nine_distinct :
    ¬ [6,6,6,6,6,3,3,3,3].Perm (symmetric 9) ∧
    ¬ [6,6,6,6,6,3,3,3,3].Perm (oddSecond 9) := by decide

#print axioms maximum
#print axioms classification
end HalfBound.Strict
