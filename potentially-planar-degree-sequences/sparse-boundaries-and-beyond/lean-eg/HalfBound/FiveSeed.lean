import HalfBound.LowIcosa
import HalfBound.LowWedge
import SparseBoundary.GraphSeries
import SparseBoundary.BranchDegree

/-! Subdividing an edge of the icosahedron gives a distinguished
degree-two vertex. Identifying these vertices across copies supplies
any even degree, at a cost of six fives per incidence. -/
namespace HalfBound
open SparseBoundary Graph

theorem fiveSeed : Planaric (2 :: List.replicate 12 5) :=
  planaric_add_two icosa ⟨5, by decide, by decide⟩

theorem even_seed (k : Nat) (he : k%2=0) : Planaric (k :: List.replicate (6*k) 5) := by
  match k with
  | 0 =>
    let Z : Graph 1 := ⟨0⟩
    exact ⟨Z, by unfold Graph.Realizes; decide, planar_of_few_high Z (by decide)⟩
  | 1 => omega
  | k + 2 =>
    have p := wedge fiveSeed (even_seed k (by omega))
    rw [show 6*(k+2)=6*k+12 by omega, Nat.add_comm k 2]
    exact p

end HalfBound
