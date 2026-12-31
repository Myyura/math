import SparseBoundary.GraphContractionLayer8
import SparseBoundary.ZeroGrowth
import SparseBoundary.FanOuter
import SparseBoundary.GraphSubdivision
import SparseBoundary.LeafLift

/-!
A single witness for the cubic and pendant predecessors of a sparse
exception.  The common residual is obtained by suppressing the new
cubic vertex after detaching its edge to the vertex being raised.
-/
namespace SparseBoundary.CommonLift
open Graph

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The same predecessor, with either a leaf or a cubic vertex attached. -/
def Both (res parent : List Nat) : Prop :=
  Planaric res ∧ Planaric (1::parent) ∧ Planaric (3::parent)

/-- Contract a chosen leg of the cubic vertex, keeping the displayed
residual subgraph. The contraction can omit the edge to the marked
vertex, so that the degree lost there is restored by the leaf. -/
theorem lift {n : Nat} {res parent : List Nat}
    {G : Graph (n+1)} (plan : G.Planar)
    (D : Graph n) (j : Fin n) (r : Fin res.length)
    (leg : G.adj 0 j.succ=true)
    (edges : ∀ i k, D.adj i k=true → G.adj i.succ k.succ=true ∨
      (i=j ∧ G.adj 0 k.succ=true) ∨ (k=j ∧ G.adj i.succ 0=true))
    (down : (List.ofFn D.degree).Perm res)
    (up : (List.ofFn (fun i : Fin res.length => res[i]+(if i=r then 1 else 0))).Perm parent)
    (full : (List.ofFn G.degree).Perm (3::parent)) : Both res parent := by
  have base := ZeroGrowth.profile (ZeroGrowth.contract plan j leg edges) down
  exact ⟨base,(planaric_perm (up.cons 1)).mp (planaric_attach_leaf base r),
    ZeroGrowth.profile plan full⟩

/-- Two nonadjacent poles 0,1 joined to the path 23456. -/
private def path : Graph 7 := ⟨0x11cefe⟩

private theorem path_planar : path.Planar := by
  apply Fan.outer_order_planar (v:=0)
  exact ⟨Fin.val, fun _ _ => Fin.ext, by decide +kernel⟩

theorem first : Both [5,5,4,4,3,3] [5,5,4,4,4,3] := by
  have p : (⟨0x16739f⟩ : Graph 7).Planar :=
    planar_subgraph_map path_planar (fun i => ([2,3,0,1,4,5,6] : List (Fin 7))[i.val]!)
      (by decide +kernel) (by decide +kernel)
  refine lift p ⟨0x5bbf⟩ 1 4 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-- The same poles and path with extra two-edge paths along 03 and 45. -/
theorem second : Both [6,5,5,5,4,3,2,2] [6,5,5,5,5,3,2,2] := by
  have q : (⟨0x8d35bf1⟩ : Graph 8).Planar :=
    degree_two_extension path_planar 0 3 (by decide) (by decide +kernel) (by decide +kernel)
  have t : (⟨0x8c9b6fb04⟩ : Graph 9).Planar :=
    degree_two_extension q 5 6 (by decide) (by decide +kernel) (by decide +kernel)
  have p : (⟨0xb0e9b0ed1⟩ : Graph 9).Planar :=
    planar_subgraph_map t (fun i => ([4,5,0,1,2,3,6,7,8] : List (Fin 9))[i.val]!)
      (by decide +kernel) (by decide +kernel)
  refine lift p ⟨0xb1d6e6a⟩ 3 4 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-- The eight-vertex graph comes from the same triangulation already
used in the small-budget construction. -/
theorem third : Both [5,4,4,4,4,4,3] [5,4,4,4,4,4,4] := by
  have q := ContractionLayer8.known (⟨0xa7cf1eb⟩ : Graph 8) (by decide +kernel)
  have p : (⟨0xadc2f27⟩ : Graph 8).Planar :=
    planar_subgraph_map q (fun i => ([1,7,0,2,3,4,5,6] : List (Fin 8))[i.val]!)
      (by decide +kernel) (by decide +kernel)
  refine lift p ⟨0x15f1f5⟩ 1 6 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-- In the double fan over the two paths 324 and 56, subdivide 03 by
vertex 7 and join it to 2. Removing pole 1 leaves an outerplane graph. -/
private def splitFan : Graph 8 := ⟨0x1b18df7⟩

private theorem splitFan_planar : splitFan.Planar := by
  apply Fan.outer_order_planar (v:=1)
  exact ⟨fun i => ([1,0,3,4,2,6,7,5] : List Nat)[i.val]!,
    by decide +kernel,by decide +kernel⟩

theorem fourth : Both [6,6,4,3,3,3,3] [6,6,5,3,3,3,3] := by
  have p : (⟨0x9863af7⟩ : Graph 8).Planar :=
    planar_subgraph_map splitFan_planar (fun i => ([7,2,0,1,3,4,5,6] : List (Fin 8))[i.val]!)
      (by decide +kernel) (by decide +kernel)
  refine lift p ⟨0x1319ff⟩ 1 2 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-- One more two-edge path along 02 of the same split fan. -/
theorem fifth : Both [7,6,5,3,3,3,3,2] [7,6,6,3,3,3,3,2] := by
  have q : (⟨0x1a8c33b3d⟩ : Graph 9).Planar :=
    degree_two_extension splitFan_planar 0 2 (by decide) (by decide +kernel) (by decide +kernel)
  have p : (⟨0x9830d4ebd⟩ : Graph 9).Planar :=
    planar_subgraph_map q (fun i => ([8,3,0,1,2,4,5,6,7] : List (Fin 9))[i.val]!)
      (by decide +kernel) (by decide +kernel)
  refine lift p ⟨0x986376f⟩ 2 2 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms fifth
end SparseBoundary.CommonLift
