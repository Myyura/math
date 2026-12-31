import DirectRun
import DirectSearchCost

/-! The actual direct-order algorithm. The two conclusions independent
of geometric inputs are soundness of each returned witness and cost.
Completeness uses the same planar separator theorem as the face order. -/
namespace Recognition.DirectResult
open SparseBoundary AlgorithmCost

def find (ds : List Nat) :=
  DirectSearch.find ds (DirectCache.schedule ds.length)

theorem find_sound (ds : List Nat) (G : Graph ds.length) (hit : find ds = some G) :
    G.Planar ∧ G.Realizes ds :=
  DirectSearch.find_sound ds _ G hit

theorem find_iff (sep : SeparatorInput.WeightedPlanarSeparator) (ds : List Nat) :
    (find ds).isSome ↔ Planaric ds := by
  cases ds with
  | nil => exact Certificate.findRealization_iff []
  | cons x ds => exact DirectSearch.find_iff x ds _ (DirectRun.ready sep x ds)

def search (x : Nat) (ds : List Nat) (f : Nat) :=
  DirectSearchCost.search x ds f (DirectCache.schedule (x::ds).length) DirectCache.fee

theorem large_reference (x : Nat) (ds : List Nat) (big : 4 ≤ (x::ds).length)
    (mass : (x::ds).sum ≤ 6*(x::ds).length) :
    (search x ds (2*(x::ds).length-5)).1 = find (x::ds) :=
  DirectSearchCost.large_reference x ds _ DirectCache.fee big mass

theorem search_cost (x : Nat) (ds : List Nat) (f : Nat) (steps : f+1 ≤ 2*(x::ds).length)
    (mass : (x::ds).sum ≤ 6*(x::ds).length) :
    Fits (x::ds).length 6000000 (search x ds f).2 :=
  DirectSearchCost.search_cost x ds f _ DirectCache.fee DirectCache.fee_bound
    DirectCache.cert steps mass

theorem search_iff (sep : SeparatorInput.WeightedPlanarSeparator) (x : Nat) (ds : List Nat)
    (big : 4 ≤ (x::ds).length) (mass : (x::ds).sum ≤ 6*(x::ds).length) :
    ((search x ds (2*(x::ds).length-5)).1).isSome ↔ Planaric (x::ds) := by
  rw [large_reference x ds big mass,find_iff sep]

end Recognition.DirectResult
