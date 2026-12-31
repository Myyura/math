import HalfBound.Apex
import HalfBound.FiveSeed

/-!
An outer path square on q ≥ 2 vertices leaves precisely six incidences
to fill after coning it. Using only spokes to fill them increases the
apex degree by six, which saves two twos when fives are scarce.
-/

namespace HalfBound
open SparseBoundary Graph Fan

private theorem petal_apex (D : Nat) (even : D%2=0) :
    Planaric (D::List.replicate D 2) := by
  have hp : Planaric [0] := by
    have h := Graph.planaric_profile (Fan.square_cone_planar 0)
    rwa [show List.ofFn (Fan.squareCone 0).degree = [0] by decide] at h
  simpa [show 2*(D/2)=D by omega] using planaric_petals hp (D/2)

/-- Meet even residual demand using at most eight twos, or at most four
when all but two incidences can be supplied by fives. Small demands
can be paid entirely in fives when there are enough icosahedra. -/
theorem better_apex {D c : Nat} (even : D%2=0) (limit : D ≤ c+8) :
    ∃ f t : Nat, f ≤ c ∧ D ≤ f+8 ∧ f ≤ D+40 ∧ f%2=0 ∧ t ≤ 8 ∧
      2*t ≤ D+8 ∧ (D ≤ c+2 → 2*t ≤ D+4) ∧ (D ≤ c+2 → t ≤ 4) ∧
      ((2*t ≤ D ∧ f + 12*t ≤ 6*D) ∨ c ≤ D+40) ∧
      Planaric (D::(List.replicate f 5 ++ List.replicate t 2)) := by
  by_cases seed : D ≤ 8 ∧ 6*D ≤ c
  · refine ⟨6*D,0,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,Or.inl ⟨by omega,by omega⟩,?_⟩
    simpa using even_seed D even
  by_cases rich : D ≤ c+2
  · by_cases small : D ≤ 4
    · exact ⟨0,D,by omega,by omega,by omega,rfl,by omega,by omega,
        by omega,by omega,Or.inr (by omega),petal_apex D even⟩
    · exact ⟨D-2,4,by omega,by omega,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,cone D (by omega) even⟩
  by_cases small : D ≤ 8
  · exact ⟨0,D,by omega,by omega,by omega,rfl,by omega,by omega,
      by omega,by omega,Or.inr (by omega),petal_apex D even⟩
  refine ⟨D-8,8,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,Or.inr (by omega),?_⟩
  have hp := planaric_petals (spoke_cone (D-8) (by omega)) 1
  rw [show D-8+6+2*1=D by omega] at hp
  have reord := (List.perm_append_comm (l₁:=List.replicate 2 2)
    (l₂:=List.replicate (D-8) 5)).append_right (List.replicate 6 2)
  rw [List.append_assoc, List.append_assoc (List.replicate (D-8) 5)] at reord
  exact (planaric_perm (reord.cons D)).mp hp

end HalfBound
