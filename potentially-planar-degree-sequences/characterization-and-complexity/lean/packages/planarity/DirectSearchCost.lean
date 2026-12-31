import DirectSearch
import DirectMeter

/-! Meter the filtered catalogue search with an explicit schedule charge.
We allow the order to be recomputed at every probe and charge it even on
a rejected record. Only the given order is used for the factor tables. -/
namespace Recognition.DirectSearchCost
open StateIso QuotientDP ElementaryCoverage AlgorithmCost LayerCost WitnessTable DirectSearch
open ElementaryCompare (orderSize pattern)
open ElementaryCost (widen localFee measured_bag)

def Certified (schedule : Schedule n) : Prop :=
  ∀ t p, schedule t = some p →
    orderSize t ≤ budget n ∧ LayoutSearch.Narrow (pattern t) (width n) p

private theorem one (n : Nat) : Fits n 0 1 := by simp [Fits]

private theorem two (n : Nat) : Fits n 1 2 := by
  change 2≤2^(1*(n.sqrt+1))
  rw [Nat.one_mul]
  exact Nat.one_lt_two_pow (by omega)

def retain (schedule : Schedule n) (fee : State n → Nat) (t : State n) :=
  (if keep schedule t then some t else none, fee t)

def preprocess (ds : List Nat) (schedule : Schedule ds.length) (fee : State ds.length → Nat) :=
  let (raw,c) := GeneratorCost.preprocess ds
  let (ts,w) := collect (retain schedule fee) raw
  (ts,c+w)

theorem preprocess_eq (ds : List Nat) (schedule : Schedule ds.length) (fee : State ds.length → Nat) :
    (preprocess ds schedule fee).1 = catalogue ds schedule := by
  simp only [preprocess,collect_val,GeneratorCost.preprocess_eq,retain,catalogue]
  rw [← List.filterMap_eq_filter]
  rfl

theorem preprocess_cost (ds : List Nat) (schedule : Schedule ds.length) (fee : State ds.length → Nat)
    (fee_bound : ∀ t, Fits ds.length 500000 (fee t)) (mass : ds.sum ≤ 6*ds.length) :
    Fits ds.length 800000 (preprocess ds schedule fee).2 := by
  let n := ds.length
  let bound := 2^(500000*(n.sqrt+1))
  let ts := (GeneratorCost.preprocess ds).1
  have t : Fits n 268428 ts.length := by
    simp only [ts,GeneratorCost.preprocess_eq]
    exact PreprocessCost.catalogue_single_exponential ds mass
  have b : Fits n 500000 bound := Nat.le_refl _
  have c := collect_cost (retain schedule fee) ts bound (fun a _ => fee_bound a)
  have h := (t.prod (b.plus (one n))).plus (one n)
  have g : Fits n 271249 (GeneratorCost.preprocess ds).2 := GeneratorCost.preprocess_cost ds mass
  exact widen (g.plus (c.trans h)) (by decide)

private def evaluate (n : Nat) (fields : Bool) (p : Equiv.Perm (Fin k)) (B : Colored k)
    (l : Nat) (A : Colored l) : Bool × Nat :=
  if l ≠ k then (false,localFee n)
  else
    let measured := BagMeter.compare (MinorWidth.relabel B p) A
    (decide (k=l) && fields && measured.1, localFee n + localFee n * (measured.2+1))

/-- The unmetered total comparator has a fallback off the filtered table.
The actual search visits only retained records and uses no such fallback. -/
def comparison (schedule : Schedule n) (fee : State n → Nat) (x t : State n) : Bool × Nat :=
  match schedule t with
  | none => (false,fee t)
  | some p =>
    let fields := IncidenceMeter.scalar t x
    let out := SparseMeter.run t fun k B =>
      if eq : k = orderSize t then SparseMeter.run x (evaluate n fields.1 p (eq ▸ B))
      else (false,0)
    (out.1,fee t + (CombinedCost.scalarFee x t + out.2))

private theorem comparison_hit (schedule : Schedule n) (fee : State n → Nat) (x t : State n)
    {p} (hit : schedule t = some p) :
    comparison schedule fee x t =
      (DirectMatch.compare x t p, fee t + (CombinedCost.scalarFee x t +
        (SparseMeter.charge t + (SparseMeter.charge x + DirectMeter.fee x t p)))) := by
  simp only [comparison,hit,SparseMeter.run_eq,↓reduceDIte,evaluate,measured_bag,
    DirectMeter.fee,DirectMatch.compare,IncidenceMeter.scalar]
  by_cases ne : orderSize x ≠ orderSize t
  · simp [ne,ne_comm.mp ne]
  · simp [ne]

theorem comparison_eq (schedule : Schedule n) (fee : State n → Nat) (x t : State n)
    (ok : keep schedule t = true) :
    (comparison schedule fee x t).1 = compareWith schedule x t := by
  obtain ⟨p,hit⟩ := Option.isSome_iff_exists.mp ok
  rw [comparison_hit _ _ _ _ hit]
  simp [compareWith,hit]

private theorem cache_bound (s : State n) : Fits n 12030 (SparseMeter.charge s) :=
  (SparseMeter.charge_cost s).trans (polynomial n 12000 10)

theorem comparison_bound (schedule : Schedule n) (fee : State n → Nat)
    (fee_bound : ∀ t, Fits n 500000 (fee t)) (cert : Certified schedule) (x t : State n) :
    Fits n 5350000 (comparison schedule fee x t).2 := by
  cases hit : schedule t with
  | none =>
    simp only [comparison,hit]
    exact widen (fee_bound t) (by decide)
  | some p =>
    obtain ⟨small,narrow⟩ := cert t p hit
    have sc : Fits n 38 (CombinedCost.scalarFee x t) :=
      (Nat.min_le_right ..).trans (polynomial n 32 2)
    have bag := DirectMeter.fee_bound x t p small narrow
    rw [comparison_hit _ _ _ _ hit]
    exact widen ((fee_bound t).plus (sc.plus ((cache_bound t).plus ((cache_bound x).plus bag)))) (by decide)

private theorem layers_eq (ds : List Nat) (schedule : Schedule ds.length)
    (fee : State ds.length → Nat) (bound k : Nat) :
    layer (fun x t => (comparison schedule fee x t).1) (catalogue ds schedule) bound (ds : Multiset Nat) k =
    layer (compareWith schedule) (catalogue ds schedule) bound (ds : Multiset Nat) k := by
  have heads (cs : List (Entry ds.length)) :
      index (fun x t => (comparison schedule fee x t).1) (catalogue ds schedule) cs =
      index (compareWith schedule) (catalogue ds schedule) cs := by
    apply List.filterMap_congr
    intro t ht
    congr 1
    funext e
    exact comparison_eq _ _ _ _ (List.mem_filter.mp ht).2
  induction k with
  | zero => exact heads _
  | succ k ih => simp only [WitnessTable.layer,ih,heads]

def search (x : Nat) (ds : List Nat) (f : Nat) (schedule : Schedule (x::ds).length)
    (fee : State (x::ds).length → Nat) :=
  let d := x::ds
  let ts := preprocess d schedule fee
  let reached := WitnessCost.run (comparison schedule fee) (fun e a => (StepCost.charged (f+1) e a).2)
    ts.1 (f+1) (d : Multiset Nat) (f+1)
  let out := OutputCost.finish d (f+1) reached.1
  (out.1,ts.2+reached.2+out.2)

theorem search_eq (x : Nat) (ds : List Nat) (f : Nat) (schedule : Schedule (x::ds).length)
    (fee : State (x::ds).length → Nat) :
    (search x ds f schedule fee).1 = realize (compareWith schedule)
      (catalogue (x::ds) schedule) (x::ds) f := by
  simp only [search,preprocess_eq,WitnessCost.output,layers_eq,OutputCost.finish_eq]

theorem search_cost (x : Nat) (ds : List Nat) (f : Nat) (schedule : Schedule (x::ds).length)
    (fee : State (x::ds).length → Nat) (fee_bound : ∀ t, Fits (x::ds).length 500000 (fee t))
    (cert : Certified schedule) (steps : f+1 ≤ 2*(x::ds).length) (mass : (x::ds).sum ≤ 6*(x::ds).length) :
    Fits (x::ds).length 6000000 (search x ds f schedule fee).2 := by
  let d := x::ds
  let n := d.length
  let T := (preprocess d schedule fee).1
  let u := 2^(5350000*(n.sqrt+1))
  have work := StepCost.measured_work (comparison schedule fee) T (f+1) (d : Multiset Nat) (f+1) u
    (show (d : Multiset Nat).card ≤ n by simp [n]) (comparison_bound schedule fee fee_bound cert)
  have steps' : Fits n 5 (f+1+1) :=
    (show f+1+1 ≤ 2*(n+2)^1 by change f+1≤2*n at steps;simp only [pow_one];omega).trans (polynomial n 2 1)
  have tc : Fits n 268428 T.length := by
    dsimp only [T]
    rw [preprocess_eq]
    exact (catalogue_length d schedule).trans (PreprocessCost.catalogue_single_exponential d mass)
  have nodes := (tc.plus (two n)).pow 2
  have parts : Fits n 17 (n^3*8) :=
    (show n^3*8≤8*(n+2)^3 by nlinarith [Nat.zero_le n, Nat.zero_le (n^2)]).trans (polynomial n 8 3)
  have transition : Fits n 3012 (3000*(n+1)^4) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n+1≤n+2) _)).trans (polynomial n 3000 4)
  have cap : Fits n 5350000 (max u (3000*(n+1)^4)) := max_le (Nat.le_refl _) (widen transition (by decide))
  have rem := work.trans (steps'.prod (((nodes.prod (parts.plus (two n))).prod (cap.plus (constant n 8)))))
  have scan := OutputCost.realize_cost (fun a b => (comparison schedule fee a b).1) T d f rfl steps
  have out : Fits n (268429+22*24) ((T.length+1)*(n+32)^24) :=
    (tc.plus (one n)).prod ((show Fits n 22 (n+32) from
       (show n+32≤ n+BoundaryState.cutoff n+32 by omega).trans (DecodeMeter.factors n)).pow 24)
  have inp := preprocess_cost d schedule fee fee_bound mass
  simp only [search,WitnessCost.output]
  exact widen ((inp.plus rem).plus (scan.trans out)) (by decide)

theorem large_reference (x : Nat) (ds : List Nat) (schedule : Schedule (x::ds).length)
    (fee : State (x::ds).length → Nat) (big : 4 ≤ (x::ds).length)
    (mass : (x::ds).sum ≤ 6*(x::ds).length) :
    (search x ds (2*(x::ds).length-5) schedule fee).1 = DirectSearch.find (x::ds) schedule := by
  rw [search_eq]
  simp only [DirectSearch.find,List.length_cons] at *
  rw [ite_eq_right (Nat.not_lt.mpr mass),ite_eq_right (Nat.not_lt.mpr big)]

theorem search_iff (x : Nat) (ds : List Nat) (schedule : Schedule (x::ds).length)
    (fee : State (x::ds).length → Nat) (ready : Ready x ds schedule) (big : 4 ≤ (x::ds).length)
    (mass : (x::ds).sum ≤ 6*(x::ds).length) :
    ((search x ds (2*(x::ds).length-5) schedule fee).1).isSome ↔ SparseBoundary.Planaric (x::ds) := by
  rw [large_reference x ds schedule fee big mass,find_iff x ds schedule ready]

end Recognition.DirectSearchCost
