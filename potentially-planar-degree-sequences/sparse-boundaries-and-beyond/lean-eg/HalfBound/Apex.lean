import HalfBound.Cone
import SparseBoundary.GraphPetals

namespace HalfBound
open SparseBoundary

/-- Supply all remaining incidences D at a single vertex. Small D uses
triangles sharing their apex. For larger D a cone supplies D-8 incidences
and four triangles supply the last eight, using at most twelve twos. -/
theorem apex {D c : Nat} (even : D%2=0) (limit : D ≤ c+8) :
    ∃ f t : Nat, f ≤ c ∧ D ≤ f+12 ∧ f ≤ D ∧ f%2=0 ∧ t ≤ 12 ∧
      Planaric (D::(List.replicate f 5 ++ List.replicate t 2)) := by
  by_cases small : D < 14
  · refine ⟨0,D,by omega,by omega,by omega,rfl,by omega,?_⟩
    have hp : Planaric [0] := by
      have h := Graph.planaric_profile (Fan.square_cone_planar 0)
      rwa [show List.ofFn (Fan.squareCone 0).degree = [0] by decide] at h
    simpa [show 2*(D/2)=D by omega] using planaric_petals hp (D/2)
  · refine ⟨D-10,12,by omega,by omega,by omega,by omega,by omega,?_⟩
    have hp := planaric_petals (cone (D-8) (by omega) (by omega)) 4
    rw [show D-8-2=D-10 by omega, show D-8+2*4=D by omega] at hp
    have reord : (List.replicate (2*4) 2 ++
          (List.replicate (D-10) 5 ++ List.replicate 4 2)).Perm
        (List.replicate (D-10) 5 ++ List.replicate 12 2) := by
      rw [← List.append_assoc]
      have p := (List.perm_append_comm (l₁:=List.replicate 8 2)
        (l₂:=List.replicate (D-10) 5)).append_right (List.replicate 4 2)
      rw [List.append_assoc (List.replicate (D-10) 5), show List.replicate 8 2 ++ List.replicate 4 2 = List.replicate 12 2 by decide] at p
      exact p
    exact (planaric_perm (reord.cons D)).mp hp

end HalfBound
