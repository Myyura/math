import RevisionSerial
import RevisionTable
import RevisionCost

/-! Proposition 5.1 for the graph predicate defined by a 3-tree order.
The graph-class equivalence, the reductions and the cost bounds here have
no unproved structural hypotheses. -/
namespace Recognition.RevisionThreeTree
open SparseBoundary TargetLanguages ThreeTreeClass RevisionCost
open RevisionClique (characterization)

/-- The structural identification holds for a graph and for its entire
degree multiset, including repeated entries. -/
theorem identification (ds : List Nat) (h : 4 ≤ ds.length) :
    Row ds ↔ HasStackedRealization ds := stacked_row_iff characterization ds h

/-- Both positive certificates refer to the ordinary graph predicates. -/
theorem certificates (ds : List Nat) :
    (MaximalRow ds ↔ ∃ w : List Bool, w.length ≤ 5*(ds.length+1)^3 ∧ checkMaximal ds w = true) ∧
    (Row ds ↔ ∃ w : List Bool, w.length ≤ 3*ds.length ∧ ordinaryCheck ds w = true) :=
  ⟨maximal_certificate ds,full_certificate characterization ds⟩

private theorem flat {ds : List Nat} : HasStackedRealization ds → Planaric ds := by
  rintro ⟨R,h⟩
  exact ⟨Transfer.graph R,Transfer.graph_realizes R,
    BipartiteMinor.stacked_planar R h _ (Transfer.same_edges R)⟩

theorem targets (bs : List Bool) :
    ∃ ds, Wire.fields (run bs).1 = some ds ∧ Wire.readDegrees (binary bs).1 = some ds ∧
      ds ≠ [] ∧ (SATBridge.SATLanguage bs ↔ MaximalRow ds) ∧
      (SATBridge.SATLanguage bs ↔ HasStackedRealization ds) ∧
      (SATBridge.SATLanguage bs ↔ Row ds) := by
  obtain ⟨ds,u,b,_,v,_,sat,st⟩ := restricted bs
  have ge := v.1
  have g : guardRow ds = true := by simp [guardRow,show ¬ds.length<4 by omega,v.2.1]
  have s := sat.trans (show Planaric ds ↔ HasStackedRealization ds from ⟨st,flat⟩)
  exact ⟨ds,u,b,fun e => by simp [e] at ge,
    sat.trans (by rw [maximal_row_iff,and_iff_right g]),s,
    s.trans (identification ds (by omega)).symm⟩

def unaryLanguage (p : List Nat → Prop) (bs : List Bool) :=
  ∃ ds, Wire.fields bs = some ds ∧ ds ≠ [] ∧ p ds

/-- Both targets receive the same explicit unary row. The charged encoder
also supplies the tagged binary representation of that row. -/
theorem reductions :
    (∃ P : Polynomial Nat, ∀ bs, (run bs).2 ≤ P.eval bs.length ∧
      (binary bs).2 ≤ P.eval bs.length) ∧
    ∀ bs, (SATBridge.SATLanguage bs ↔ unaryLanguage MaximalRow (run bs).1) ∧
      (SATBridge.SATLanguage bs ↔ unaryLanguage Row (run bs).1) ∧
      (SATBridge.SATLanguage bs ↔ Wire.degreeLanguage MaximalRow (binary bs).1) ∧
      (SATBridge.SATLanguage bs ↔ Wire.degreeLanguage Row (binary bs).1) := by
  refine ⟨RevisionCost.reduction.1,fun bs => ?_⟩
  obtain ⟨ds,u,b,ne,m,_,t⟩ := targets bs
  simp only [Wire.degreeLanguage,unaryLanguage,u,b,Option.some.injEq,exists_eq_left',
    and_iff_right ne]
  exact ⟨m,t,m,t⟩

/-- Below order four the only accepted 3-tree is the triangle. The
constant comparison fits within the existing precheck allowance. -/
def algorithm (ds : List Nat) : Bool × Nat :=
  if ds.length < 4 then (ds.isPerm [2,2,2], 12*(ds.length+2)^3) else StackedTable.run ds

theorem recognizes (ds : List Nat) : (algorithm ds).1 = true ↔ Row ds := by
  unfold algorithm
  split
  · rename_i h
    exact List.isPerm_iff.trans (small_iff ds h).symm
  · exact (StackedTable.run_iff ds).trans (serial_iff characterization ds (by omega)).symm

theorem same_cost (ds : List Nat) : (algorithm ds).2 = (StackedTable.run ds).2 := by
  unfold algorithm
  split
  · rename_i h
    have no : StackedTable.checks ds ≠ true := fun a =>
      Nat.not_le.mpr h ((StackedTable.checks_spec ds).mp a).1
    simp [StackedTable.run,no]
  · rfl

/-- Both post-input bounds with explicit constants. -/
theorem complexity (ds : List Nat) (hn : 2 ≤ ds.length) :
    let n := ds.length
    let j := ds.toFinset.card
    (algorithm ds).2 ≤ 100000000*(n+2)^16*StackedTable.profileCount ds^3 ∧
    ((algorithm ds).2 : ℝ) ≤ (n:ℝ)^59 * (1 + (n:ℝ)/(j:ℝ)^2)^(144*j) := by
  rw [same_cost]
  exact ⟨StackedTable.cost ds,StackedTable.Revision.run_refined ds hn⟩

theorem fixed_types (ds : List Nat) :
    (algorithm ds).2 ≤ 100000000*(ds.length+2)^(16+3*ds.toFinset.card) := by
  rw [same_cost]
  exact StackedTable.fixed_types ds

open Asymptotics Filter Real

theorem sparse {α : Type*} {l : Filter α} (d : α → List Nat)
    (growth : Tendsto (fun i => ((d i).length : ℝ)) l atTop)
    (few : (fun i => ((d i).toFinset.card : ℝ)) =o[l] (fun i => √(d i).length)) :
    (fun i => log (algorithm (d i)).2) =o[l] (fun i => √(d i).length) := by
  simp only [same_cost]
  exact StackedTable.Revision.log_cost_small d growth few

theorem logarithmic {α : Type*} {l : Filter α} (d : α → List Nat)
    (growth : Tendsto (fun i => ((d i).length : ℝ)) l atTop)
    (few : ∀ᶠ i in l, ((d i).toFinset.card : ℝ) ≤ √(d i).length / log (d i).length) :
    (fun i => log (algorithm (d i)).2) =O[l]
      (fun i => √(d i).length * log (log (d i).length) / log (d i).length) := by
  simp only [same_cost]
  exact StackedTable.Revision.log_cost_sparse d growth few

#print axioms identification
#print axioms certificates
#print axioms reductions
#print axioms recognizes
#print axioms complexity
#print axioms sparse
#print axioms logarithmic
end Recognition.RevisionThreeTree
