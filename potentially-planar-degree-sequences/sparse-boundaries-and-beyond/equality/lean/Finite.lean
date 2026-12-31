import Cover
import Data
import Narrow


namespace HalfBound.Strict
open SparseBoundary HalfBound.StackCert
set_option maxHeartbeats 3000000

theorem all_residual : ResidualCovered keys := high_sound high_checked

/-- Up to order 15, any candidate must be named (orders 8 and 9)
or narrow (orders 10 to 15). -/
theorem small_candidates {h : List ℕ} (hp : 8 ≤ h.length) (mx : h.length ≤ 15)
    (lo : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (maxi : (h.length-4)/2 ≤ T h) :
    (h.length ≤ 9 ∧ ∃ d ∈ named, h.Perm d) ∨
    (10 ≤ h.length ∧ h.length ≤ 2*(h.count 3/2)+5) := by
  by_contra bad
  have ex : ∀ d : List ℕ, d.Perm h → exempt d = false := by
    intro d perm
    have len := perm.length_eq
    have ctr := perm.count_eq 3
    unfold exempt
    split
    · have nd : d ∉ named := fun m => bad (.inl ⟨by omega,d,m,perm.symm⟩)
      simpa using nd
    · have wide : ¬ d.length ≤ 2*(d.count 3/2)+5 :=
        fun m => bad (.inr ⟨by omega,by omega⟩)
      simpa using wide
  have bound := low_sound low_checked hp mx lo sum hg ex
  omega

/-- Once the skeleton parameters of a hypothetical wide maximizer
satisfy the bounds of the paper, at least one construction must succeed.
A failure would put the list among the individually realized cases. -/
theorem must_pass {h : List ℕ} (hp : 16 ≤ h.length)
    (lo : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (maxi : (h.length-4)/2 ≤ T h)
    {N x b y w d : ℕ} (order : h.length = N+2*x+b+2*y)
    (a3 : x = h.count 3/2) (a4 : b = h.count 4) (a5 : y = h.count 5/2)
    (few : N+2*x+b+2*y ≤ 69) (size : 2 ≤ N) (wide : 6 ≤ N+b+2*y)
    (pair : N = 2 → x ≤ y+1)
    (res : d ≤ y+(if N = 2 then 1 else 0)-x)
    (fw : w ≤ b) (small : N ≤ 4 → w = b)
    (units : d+(if N = 2 then 1 else 0) ≤ 3*x+w+y) :
    test N x w y d b = true := by
  rcases coverage size (by omega) (by omega) wide pair res fw small units with good|key
  · exact good
  have k : keyOf h ∈ keys := by
    unfold keyOf
    rw [←a3,←a4,←a5,show h.length-b-2*x-2*y=N by omega]
    exact key
  have bound := all_residual (by omega) lo sum hg k
  omega

#print axioms seeds_ok
#print axioms small_candidates
#print axioms all_residual
#print axioms must_pass
#print axioms narrow_singles
end HalfBound.Strict
