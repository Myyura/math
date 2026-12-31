import WireOutput
import ListingResult

/-! Run from lean-wagner after building WireOutput and ListingResult.
These declarations follow the actual saved-order algorithm. -/
open Recognition
#print axioms DirectCut.count
#print axioms DirectCut.count_exp
#print axioms DirectCut.arc_count
#print axioms DirectCut.table_size
#print axioms DirectCut.find_spec
#print axioms DirectCut.find_nonempty
#print axioms DirectCut.find_some
#print axioms DirectTree.build_some
#print axioms DirectTree.build_spec
#print axioms DirectTree.calls_linear
#print axioms DirectWork.tests_sharp
#print axioms DirectWork.sharp
#print axioms DirectWork.single_exponential
#print axioms DirectPost.hierarchy_spec
#print axioms DirectPost.perm_narrow
#print axioms DirectPost.order_spec
#print axioms DirectPlan.plan_sound
#print axioms DirectPlan.plan_spec
#print axioms DirectSites.number
#print axioms DirectPin.vertex
#print axioms DirectPin.side
#print axioms DirectPieces.component_iff
#print axioms BlockRouting.model_spec
#print axioms DirectPieces.model
#print axioms DirectRoute.decoded
#print axioms DirectMatch.checked_sound
#print axioms DirectMatch.checked_spec
#print axioms DirectMatch.compare_correct
#print axioms DirectMeter.plan_bound
#print axioms DirectMeter.fee_bound
#print axioms DirectSchedule.attempt_cert
#print axioms DirectSchedule.trial_bound
#print axioms DirectCache.hit
#print axioms DirectCache.cert
#print axioms DirectCache.creation_bound
#print axioms DirectCache.fee_bound
#print axioms DirectRun.prefix_order
#print axioms DirectRun.ready
#print axioms DirectSearch.catalogue_branch
#print axioms DirectSearchCost.comparison_bound
#print axioms DirectSearchCost.search_eq
#print axioms DirectResult.find_sound
#print axioms DirectResult.find_iff
#print axioms DirectResult.search_iff
#print axioms DirectResult.search_cost
#print axioms WireSearch.find_iff
#print axioms WireCost.construct_iff
#print axioms WireCost.construct_cost
#print axioms WireCost.run_iff
#print axioms WireOutput.accepts
#print axioms WireOutput.sound
#print axioms WireOutput.cost
#print axioms ListingResult.membership
#print axioms ListingResult.no_duplicates
#print axioms ListingResult.runtime

namespace DirectExamples
open StateIso
-- Figure 9. The primal sites are a,b,c,x,y and the midpoints are in
-- order ab,bc,cx,xa,bx,ay,yc,ca. The last three sites are cut faces.
def segments : List (Nat × Nat) :=
  [(0,5),(1,5),(1,6),(2,6),(2,7),(3,7),(3,8),(0,8),
   (1,9),(3,9),(0,10),(4,10),(4,11),(2,11),(2,12),(0,12)]
def spokes : List (Nat × Nat) :=
  [(5,13),(8,13),(9,13),(6,14),(7,14),(9,14),(10,15),(11,15),(12,15)]
def undirected (es : List (Nat × Nat)) (i j : Fin n) :=
  es.contains (i.val,j.val) || es.contains (j.val,i.val)
def aux : Colored 16 := ⟨fun _ => 0, undirected (segments ++ spokes)⟩
def base : Colored 13 where
  color i := if i.val < 5 then 4 else if i.val = 9 then 2 else 1
  edge i j := undirected segments i j ||
    ((5 ≤ i.val && i.val ≤ 8) && (5 ≤ j.val && j.val ≤ 8)) || (10 ≤ i.val && 10 ≤ j.val)
def site (i : Fin 13) : Option (Fin 16) := some (i.castLE (by decide))
def sets := DirectPieces.pieces base site (undirected spokes)
def pattern := SparseCompare.graph base
def membership := (List.finRange _).map fun v =>
  ((List.finRange 16).filter fun i => decide (i ∈ sets v)).map Fin.val
#guard membership.drop 13 == [[5,6,7,8,9,13,14],[10,11,12,15]]
-- One illustrative hierarchy. The executable search may choose a different cut.
def given (x : Fin 16) : List Nat :=
  if x.val < 3 then [] else if [4,10,11,12,15].contains x.val then [0] else [1]
#guard (DirectPost.order sets given).map Fin.val == [3,5,6,7,8,9,13,4,10,11,12,14,0,1,2]
def computed := DirectPlan.plan aux sets
#guard computed.any (DirectMatch.fits pattern 8)
#guard (DirectMatch.checked 16 0 pattern aux sets).isNone
#guard (DirectMatch.checked 15 15 pattern aux sets).isNone
#guard (DirectMatch.checked 16 8 pattern aux sets).isSome
-- Empty and singleton auxiliaries, cache reuse across target fields.
def empty : Colored 0 := ⟨fun _ => 0,fun _ _ => false⟩
#guard (DirectMatch.checked 0 0 empty empty (fun _ => ∅)).isSome
#guard (DirectPlan.plan (n := 1) (m := 1) ⟨fun _ => 0,fun _ _ => false⟩ (fun _ => {0})).isSome
def zero := BoundaryState.blank 4 ([2,1,2,1] : List Nat) 4 4
def other := BoundaryState.blank 4 ([2,2,0,0] : List Nat) 4 4
#guard (DirectCache.prepare 4 []).any fun r => (DirectCache.lookup [r] zero).isSome
#guard DirectMatch.compare zero zero (Equiv.refl _)
#guard !(DirectMatch.compare other zero (Equiv.refl _))
-- The wire-level small-input branch and rejection of malformed data.
#guard (WireOutput.run (Wire.degrees [1,2,1])).1.map (fun w => w.2.length) == some 2
#guard (WireOutput.run (Wire.degrees [2,2,1])).1.isNone
#guard (WireOutput.run [true]).1.isNone
#guard (WireOutput.run []).1.isNone
end DirectExamples

-- Inspect the executable definitions, independently of which legacy
-- modules remain imported for their data types and shared lemmas.
open Lean in
private partial def visitProgram (env : Environment) (decl : Name)
    (seen : NameSet) : NameSet := Id.run do
  if seen.contains decl then return seen
  let seen := seen.insert decl
  let some (.defnInfo info) := env.find? decl | return seen
  return info.value.getUsedConstants.foldl (fun s d => visitProgram env d s) seen

open Lean in
run_cmd do
  for entry in [``WireOutput.run, ``ListingResult.enumerate] do
    let reached := visitProgram (← getEnv) entry {}
    for required in [``DirectCut.find, ``DirectTree.build, ``DirectPost.perm, ``DirectCache.prepare,
        ``DirectCache.lookup, ``BagMeter.compare] do
      unless reached.contains required do throwError "{entry} does not use {required}"
    for old in [``LayoutSearch.pool, ``LayoutSearch.ordered, ``LayoutMeter.run,
        ``ElementaryRun.find, ``ElementaryCost.search] do
      if reached.contains old then throwError "{entry} still calls {old}"
