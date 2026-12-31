import Stability
import NarrowGraph

namespace HalfBound.Strict
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Extremal PlanarDegreeSequences.Spectrum

/-- Long near-extremal lists have an almost entirely cubic tail. -/
theorem long_tail {h : List ℕ} {δ : ℕ}
    (hp : 69+12*δ < h.length) (lo : ∀ i ∈ h, 3 ≤ i)
    (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (near : h.length ≤ 2*T h + 5 + 2*δ) :
    h.length - 2*(h.count 3/2) ≤ 5+2*δ := by
  have high := (bounds (by omega) lo sum hg near)
  omega

/-- A separate proof independent of the finite calculation. -/
theorem direct {h : List ℕ} (hp : 70 ≤ h.length)
    (lo : ∀ i ∈ h, 3 ≤ i) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    (h.length-4)/2 ≤ T h ↔ h.Perm (symmetric h.length) ∨
      (h.length%2=1 ∧ h.Perm (oddSecond h.length)) := by
  constructor
  · intro peak
    have narrow := long_tail (δ:=0) (by omega) lo sum hg (by omega)
    rcases narrow_graph (by omega) lo sum hg (by omega) with g|s|small
    · exact .inl g
    · exact .inr s
    · omega
  · intro e
    exact (witness_value (by omega) e).ge

/-- Express the stability statements directly in terms of the gap
from the actual maximum, without needing its exact value. -/
theorem stability_gap {h : List ℕ} (hp : 4 ≤ h.length)
    (lo : ∀ i ∈ h, 3 ≤ i) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    let δ := M h.length - T h
    h.length - h.count 3 ≤ 69+12*δ ∧
    (69+12*δ < h.length → h.length - h.count 3 ≤ 5+2*δ) := by
  by_cases small : h.length < 8
  · dsimp; omega
  have lower := (extremal (show 8 ≤ h.length by omega)).2.1
  let δ := M h.length - T h
  have near : h.length ≤ 2*T h+5+2*δ := by unfold δ; omega
  have s := stability hp lo sum hg near
  refine ⟨by omega,?_⟩
  intro size
  have s' := long_tail size lo sum hg near
  omega

theorem direct_maximum {p : ℕ} (hp : 70 ≤ p) :
    M p = (p-4)/2 ∧ T (symmetric p) = M p := by
  obtain ⟨gr,lb,_⟩ := extremal (by omega : 8 ≤ p)
  have ub : M p ≤ (p-4)/2 := by
    obtain ⟨h,l,lo,s,g,m⟩ := gr.1
    subst p
    rw [← T_of_minimum m]
    by_contra! bad
    have cases := (direct hp lo s g).mp bad.le
    exact bad.ne (witness_value (by omega) cases).symm
  exact ⟨le_antisymm ub lb, (T_symmetric (by omega)).trans (le_antisymm lb ub)⟩

theorem direct_classification {h : List ℕ} (hp : 70 ≤ h.length)
    (lo : ∀ i ∈ h, 3 ≤ i) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    T h = M h.length ↔ h.Perm (symmetric h.length) ∨
      (h.length%2=1 ∧ h.Perm (oddSecond h.length)) := by
  rw [(direct_maximum hp).1]
  exact ⟨fun e => (direct hp lo sum hg).mp e.ge, witness_value (by omega)⟩

#print axioms long_tail
#print axioms direct
#print axioms stability_gap
#print axioms direct_maximum
#print axioms direct_classification
end HalfBound.Strict
