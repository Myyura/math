import RevisionReduction
import ComplexityCost

/-! A metered implementation of the nineteen-round numerical reduction.
The cost convention is the stream-visit RAM of ComplexityCost. Every scan,
including a copy made by append, has an extra terminal visit. The eight
colours use fixed interval formulae, with no partner search. -/
namespace Recognition.RevisionCost
open Reduction RevisionBase RevisionMatching RevisionReduction EliminationResult ComplexityCost

private def scan (v : α) (n : Nat) : Meter α := ⟨v,n+1⟩
private def copy (xs ys : List α) := scan (xs ++ ys) xs.length
private def map (f : α → β) (xs : List α) := scan (xs.map f) xs.length
private def fill (n : Nat) (d : Nat) := scan (List.replicate n d) n

private def expand (f : α → Meter (List β)) : List α → Meter (List β)
  | [] => ⟨[],1⟩
  | i :: is =>
    let a := f i
    let b := expand f is
    let l := copy a.value b.value
    ⟨l.value,1+a.work+b.work+l.work⟩

private theorem expand_value (f : α → Meter (List β)) (is : List α) :
    (expand f is).value = is.flatMap (fun i => (f i).value) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [expand,copy,scan,ih]

private theorem expand_work (f : α → Meter (List β)) (is : List α) (k : Nat)
    (h : ∀ i ∈ is, (f i).work+(f i).value.length ≤ k) :
    (expand f is).work ≤ 1+is.length*(k+2) := by
  induction is with
  | nil => simp [expand]
  | cons i is ih =>
    have := h i (by simp)
    have := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp [expand,copy,scan,Nat.succ_mul]
    omega

/-- Length, sum and range validation precede all allocation proportional
to mB. Thus even a malformed tuple cannot force a large layer expansion. -/
private def check (I : Instance) : Meter Bool :=
  let len := scan I.weights.length I.weights.length
  let total := scan I.weights.sum I.weights.length
  let tests := scan (I.weights.all (fun w => decide (I.capacity < 4*w ∧ 2*w < I.capacity)))
    I.weights.length
  let ok := decide (0 < I.bins ∧ len.value=3*I.bins ∧ total.value=I.bins*I.capacity) && tests.value
  ⟨ok,len.work+total.work+tests.work+5⟩

private theorem check_value (I : Instance) : (check I).value = true ↔ Valid I := by
  simp [check,scan,Valid,List.all_eq_true]
  constructor
  · rintro ⟨h,r⟩; obtain ⟨b,l,t⟩ := of_decide_eq_true h; exact ⟨b,l,t,r⟩
  · rintro ⟨b,l,t,r⟩; exact ⟨decide_eq_true ⟨b,l,t⟩,r⟩

/-- The bonus sequence is produced in groups of four. The starts and
the first two X types have degree 4 and occupy a single run. -/
private def base (I : Instance) : Meter (List Nat) :=
  let sk := scan (skeletonBase I.bins) (startA I)
  let add := scan (bonus I.bins) I.bins
  let old := scan (List.zipWith (·+·) sk.value add.value) (startA I)
  let front := fill (3*I.bins + 2*mass I) 4
  let caps := fill (3*I.bins) 3
  let back := fill (2*mass I) 4
  let items := map (fun w => 5+4*w) I.weights
  let roots := fill I.bins (12+4*I.capacity)
  let a := copy old.value front.value
  let b := copy a.value caps.value
  let c := copy b.value back.value
  let d := copy c.value items.value
  let e := copy d.value roots.value
  ⟨e.value,sk.work+add.work+old.work+front.work+caps.work+back.work+items.work+roots.work+
    a.work+b.work+c.work+d.work+e.work⟩

private theorem base_value (I : Instance) : (base I).value = q I := rfl

private theorem base_work (I : Instance) (v : Valid I) : (base I).work ≤ 12*(s I+2) := by
  have l : (List.zipWith (·+·) (skeletonBase I.bins) (bonus I.bins)).length =
      4*I.bins+3 := core_length _
  simp only [base,scan,fill,map,copy,List.length_append,List.length_replicate,
    List.length_map,l,startA,s,v.2.1]
  omega

private def pairs (I : Instance) (c : Nat) : Meter (List Edge) :=
  let ids := scan (List.range (width I c)) (width I c)
  let es := map (edge I c) ids.value
  ⟨es.value,ids.work+es.work+1⟩

private def testsFor (ms : List Mark) (c : Nat) : Meter (List Test) :=
  let part := scan (ms.filter (fun m => m.edge.color == c)) ms.length
  ⟨sides c part.value,part.work+2⟩

/-- The two tests for a colour share their list of markers. The cost
includes all eight scans of the full marker list. -/
private def prepare (I : Instance) (n : Nat) : Meter (List Test) :=
  let colors := scan (List.range 8) 8
  let es := expand (pairs I) colors.value
  let ix := scan es.value.zipIdx es.value.length
  let ms := map (fun (e,j) => Mark.mk e (fullOrder n+j)) ix.value
  let ts := expand (testsFor ms.value) colors.value
  ⟨full :: full :: full :: ts.value,colors.work+es.work+ix.work+ms.work+ts.work+3⟩

private theorem edges_value (I : Instance) :
    (expand (pairs I) (List.range 8)).value = edges I := by
  rw [expand_value]; rfl

private theorem prepare_value (I : Instance) (v : Valid I) :
    (prepare I (q I).length).value = program (inst I v) := by
  simp only [prepare,scan,map,expand_value]; rfl

private theorem prepare_work (I : Instance) (n : Nat) :
    (prepare I n).work ≤ 64*(s I+3) := by
  have a := expand_work (pairs I) (List.range 8) (3*s I+3) (by
    intro i hi
    have := (intervals I (List.mem_range.mp hi)).2
    simp only [pairs,scan,map,List.length_map,List.length_range]
    omega)
  have b (ms : List Mark) := expand_work (testsFor ms) (List.range 8) (ms.length+5) (by
    intro i _
    simp only [testsFor,sides,scan,bothSides]
    split <;> simp)
  let ms := (edges I).zipIdx.map (fun z => Mark.mk z.1 (fullOrder n+z.2))
  have t := b ms
  have ht : ms.length = 4*mass I+9*I.bins := by simp [ms,edges_length]
  simp only [List.length_range,ht] at a t
  simp only [prepare,scan,map,edges_value,edges_length,List.length_zipIdx]
  unfold ms at t
  unfold s at *
  omega

/-- The metered compiler has no noncomputable parameters. Its only
input consists of the weights, number of bins and bin capacity. -/
def compile (I : Instance) : Meter (List Nat) :=
  let ok := check I
  if ok.value then
    let ds := base I
    let n := scan ds.value.length ds.value.length
    let ts := prepare I n.value
    let z := applyLayers ⟨ds.value,0⟩ ts.value
    ⟨z.value.degrees,ok.work+ds.work+n.work+ts.work+z.work⟩
  else ⟨malformedOutput,ok.work+6⟩

theorem compile_value (I : Instance) : (compile I).value = result I := by
  by_cases h : Valid I
  · simp only [compile,check_value,h,ite_true,base_value,scan,prepare_value I h,
      applyLayers_value,result]
    rfl
  · simp [compile,check_value,h,result]

def maxOrder (u : Nat) := 3^19*(14*u+3)
def workBound (u : Nat) :=
  let n := maxOrder u
  2048*(u+1)+1+19*(13+7*n+n*(6+3*n))

theorem size_bound (I : Instance) {u : Nat} (hu : unarySize I ≤ u) :
    (result I).length ≤ maxOrder u := by
  unfold unarySize at hu
  unfold maxOrder
  by_cases v : Valid I
  · have := v.2.2.1
    apply (RevisionReduction.size I v).2.2.1.trans
    unfold s mass; omega
  · simp [result,v,malformedOutput]; omega

theorem compile_work (I : Instance) {u : Nat} (hu : unarySize I ≤ u) :
    (compile I).work ≤ workBound u := by
  have chk : (check I).work = 3*(I.weights.length+1)+5 := by simp [check,scan]; omega
  have bound := size_bound I hu
  unfold unarySize at hu
  by_cases v : Valid I
  · have sv : s I ≤ 14*u+3 := by have := v.2.2.1; unfold s mass; omega
    have r := run_subset _ (base_valid I v) _ (included _)
    have w := applyLayers_work r
    have ln := (RevisionReduction.size I v).1
    have eq : result I = row (inst I v) := by simp [result,v]
    rw [eq] at bound
    let n := (row (inst I v)).length
    change (applyLayers ⟨q I,0⟩ (program (inst I v))).work ≤
      1 + (program (inst I v)).length * (13+7*n+n*(6+3*n)) at w
    rw [ln] at w
    have up : n*(6+3*n) ≤ maxOrder u*(6+3*maxOrder u) :=
      Nat.mul_le_mul bound (by unfold n; omega)
    have b := base_work I v
    have p := prepare_work I (q I).length
    simp only [compile,check_value,v,ite_true,base_value,scan,prepare_value I v,workBound,chk]
    have l := q_length I v
    change n ≤ maxOrder u at bound
    omega
  · simp only [compile,check_value,v,ite_false,chk,workBound]
    omega

end Recognition.RevisionCost
