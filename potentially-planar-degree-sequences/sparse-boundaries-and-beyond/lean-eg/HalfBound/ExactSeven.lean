import SparseBoundary.GraphContractionLayer7
import Mathlib.Data.Fin.VecNotation

/-! The seven-vertex base for the odd-order, four-pole case. -/
namespace HalfBound
open SparseBoundary SparseBoundary.Graph

/-- On 0,1,2,3 take the tetrahedron and add face centres on
012, 013, 023 in that order. -/
def sevenBase : Graph 7 := ⟨0x6adff⟩

private def sevenLabels : Fin 7 → Fin 7 := ![0,2,5,6,4,3,1]

theorem sevenPlanar : sevenBase.Planar :=
  planar_subgraph_map (ContractionLayer7.known (⟨0x17dd6b⟩ : Graph 7) (by decide +kernel))
    sevenLabels (by decide +kernel) (by decide +kernel)

theorem sevenDegree : sevenBase.degree = ![6,5,5,5,3,3,3] :=
  funext (by decide +kernel)

theorem sevenEdge :
    ∀ i j : Fin 7, i.val < 4 → j.val < 4 → i ≠ j → sevenBase.adj i j=true := by
  decide +kernel

end HalfBound

