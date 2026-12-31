import HalfBound.ExactCompletion
import HalfBound.ExactScreenRuntime

/-!
Each of d two-incidence contributions to an apex may independently
use a triangle or a subdivided icosahedron. Their only common vertex
is the apex.
-/
namespace HalfBound.Strict
open SparseBoundary
open private payment from HalfBound.ExactCompletion

def ExtPay (d f t : ℕ) : Prop :=
  ApexPay d f t ∨ ∃ s, s ≤ d ∧ f = 6*s ∧ t = 2*(d-s)

/-- Subdivide one edge in each of s icosahedra, identify the s new
vertices and attach d-s triangles there. The case s=0 starts with an
isolated vertex. -/
theorem mixed_apex {d s : ℕ} (hs : s ≤ d) :
    Planaric (2*d :: (List.replicate (12*s) 5 ++ List.replicate (2*(d-s)) 2)) := by
  have q := planaric_petals (even_seed (2*s) (by omega)) (d-s)
  rw [show 2*s+2*(d-s)=2*d by omega, show 6*(2*s)=12*s by omega] at q
  exact (planaric_perm (List.perm_append_comm.cons _)).mp q

theorem ext_payment {d f t : ℕ} (apex : ExtPay d f t) :
    Planaric (2*d :: (List.replicate (2*f) 5 ++ List.replicate t 2)) := by
  rcases apex with old | ⟨s,hs,rfl,rfl⟩
  · exact payment old
  · rw [show 2*(6*s)=12*s by omega]
    exact mixed_apex hs

#print axioms mixed_apex
#print axioms ext_payment
end HalfBound.Strict
