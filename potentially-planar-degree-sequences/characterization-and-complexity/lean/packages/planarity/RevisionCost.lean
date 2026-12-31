import RevisionMeter
import UnaryHardness

/-! Concrete SAT bit strings to ordinary degree lists, in unary and in binary.
The two encoders use the same metered nineteen-round table, including the
fixed negative answer on malformed inputs. -/
namespace Recognition.RevisionCost
open Reduction SparseBoundary ComplexityCost SATBridge Hardness.Cert Polynomial

/-- Read CNF syntax, execute the certified SAT-to-unary-3-partition chain
and charge a linear scan of the intermediate unary output. -/
def decoded (bs : List Bool) : Meter Instance :=
  let p := SATCost.parse bs
  match p.1 with
  | none => ⟨⟨[],0,0⟩,p.2+1⟩
  | some x =>
    let y := satToThree.code.eval x
    ⟨importPartition (decodeNumberTargetUnary y),
      p.2+satToThree.code.cost x+20*(NumberTargetUnaryTy.size y+1)+1⟩

theorem decoded_iff (bs : List Bool) :
    SATLanguage bs ↔ Valid (decoded bs).value ∧ ThreePartition (decoded bs).value := by
  simp only [decoded,SATCost.parse_value,SATLanguage]
  cases readSAT bs with
  | none => simp [Valid]
  | some x =>
    simp only [Option.some.injEq]
    refine Iff.trans ?_ (sat_iff_partition x)
    exact ⟨fun ⟨z,h,p⟩ => h.symm ▸ p, fun p => ⟨x,rfl,p⟩⟩

theorem decoded_work :
    ∃ U F : Polynomial Nat, ∀ bs : List Bool,
      unarySize (decoded bs).value ≤ U.eval bs.length ∧
      (decoded bs).work ≤ F.eval bs.length := by
  obtain ⟨a,d,pre⟩ := wire_prefix_polynomial
  obtain ⟨b,k,target⟩ := satToThree.code.cost_size_le_polyBound
  let z := (X : Polynomial Nat)
  let U := 11 + C a*(4*z+2)^d
  let A := C b*(4*z+2)^k
  refine ⟨U,10*(z+2)^2+U+20*(A+1)+1,fun bs => ?_⟩
  have parse := SATCost.parse_fee bs
  simp only [decoded,SATCost.parse_value]
  cases h : readSAT bs with
  | none =>
    simp [unarySize,z,U,A]
    omega
  | some x =>
    have u := pre bs x h
    have aux := target x
    have sl := read_sat_size bs h
    change satToThree.code.cost x + NumberTargetUnaryTy.size (satToThree.code.eval x) ≤
      b*(SatTy.size x+1)^k at aux
    have e : NumberTargetUnaryTy.size (satToThree.code.eval x) ≤ b*(4*bs.length+2)^k :=
      (Nat.le_add_left ..).trans (aux.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    unfold instanceOfSAT at u
    simp [U,A,z] at e ⊢
    omega

def table (bs : List Bool) : Meter (List Nat) :=
  let I := decoded bs
  let ds := compile I.value
  ⟨ds.value,I.work+ds.work+1⟩

theorem table_spec (bs : List Bool) :
    TableValid (table bs).value ∧ Promise.ThreeConnectedRow (table bs).value ∧
    (SATLanguage bs ↔ Planaric (table bs).value) ∧
    (Planaric (table bs).value → HasStackedRealization (table bs).value) := by
  obtain ⟨v,c,e,s⟩ := RevisionReduction.promised (decoded bs).value
  simp only [table,compile_value]
  exact ⟨v,c,(decoded_iff bs).trans e.symm,s⟩

/-- One polynomial bounds the common output order, the other the work
spent through the last layer, before the choice of output format. -/
theorem table_work :
    ∃ N T : Polynomial Nat, ∀ bs : List Bool,
      (table bs).value.length ≤ N.eval bs.length ∧ (table bs).work ≤ T.eval bs.length := by
  obtain ⟨U,F,good⟩ := decoded_work
  let N := C (3^19)*(14*U+3)
  let W := 2048*(U+1)+1+19*(13+7*N+N*(6+3*N))
  refine ⟨N,F+W+1,fun bs => ?_⟩
  obtain ⟨a,b⟩ := good bs
  have n := size_bound _ a
  have c := compile_work _ a
  simp only [table,compile_value]
  constructor
  · simpa [N,maxOrder] using n
  · have cw : (compile (decoded bs).value).work ≤ W.eval bs.length := by
      simpa [W,N,workBound,maxOrder] using c
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_add]
    exact Nat.add_le_add_right (Nat.add_le_add b cw) _

private def unary : List Nat → List Bool × Nat
  | [] => ([],1)
  | n::ns =>
    let out := unary ns
    (List.replicate n true ++ false::out.1,out.2+2*n+3)

private theorem unary_spec (ds : List Nat) :
    (unary ds).1 = Wire.unary ds ∧ (unary ds).2 = 1+2*ds.sum+3*ds.length := by
  induction ds with
  | nil => simp [unary,Wire.unary]
  | cons n ns ih =>
    obtain ⟨v,w⟩ := ih
    constructor
    · change List.replicate n true ++ false::(unary ns).1 = _
      rw [v]
      simp [Wire.unary,List.append_assoc]
    · change (unary ns).2 + 2*n + 3 = _
      rw [w]; simp only [List.sum_cons,List.length_cons]; omega

def run (bs : List Bool) : List Bool × Nat :=
  let ds := table bs
  let out := unary ds.value
  (out.1,ds.work+out.2+1)

def binary (bs : List Bool) : List Bool × Nat :=
  let ds := table bs
  let out := SATCost.emit ds.value
  (out.1,ds.work+out.2+1)

theorem restricted (bs : List Bool) : ∃ ds, Wire.fields (run bs).1 = some ds ∧
    Wire.readDegrees (binary bs).1 = some ds ∧ (run bs).1.length + 12 = 7*ds.length ∧
    TableValid ds ∧ Promise.ThreeConnectedRow ds ∧
    (SATLanguage bs ↔ Planaric ds) ∧ (Planaric ds → HasStackedRealization ds) := by
  have t := table_spec bs
  refine ⟨(table bs).value,?_,?_,?_,t⟩
  · simp only [run,(unary_spec _).1,Wire.fields_unary]
  · simp only [binary,SATCost.emitted,Wire.degrees_round_trip]
  · simp only [run,(unary_spec _).1,Wire.unary_length]
    have := t.1.2.1
    omega

theorem polynomial_work :
    ∃ P : Polynomial Nat, ∀ bs : List Bool,
      (run bs).2 ≤ P.eval bs.length ∧ (binary bs).2 ≤ P.eval bs.length ∧
      (run bs).1.length ≤ P.eval bs.length ∧ (binary bs).1.length ≤ P.eval bs.length := by
  obtain ⟨N,T,bound⟩ := table_work
  refine ⟨T + 15*N + 4*(13*N+1)^2 + 2,fun bs => ?_⟩
  obtain ⟨n,w⟩ := bound bs
  have v := (table_spec bs).1.2.1
  have len : (Wire.degrees (table bs).value).length ≤ 13*N.eval bs.length :=
    (Wire.degrees_length _).trans (by omega)
  have b := (SATCost.emission_fee (table bs).value).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) _))
  simp [run,binary,(unary_spec _).1,(unary_spec _).2,Wire.unary_length]
  omega

theorem unary_correct (bs : List Bool) :
    SATLanguage bs ↔ UnaryHardness.Language (run bs).1 := by
  obtain ⟨d,e,_,_,v,_,h,_⟩ := restricted bs
  have ne : d ≠ [] := by intro a; have := v.1; simp [a] at this
  simpa [UnaryHardness.Language,e,ne] using h

theorem binary_correct (bs : List Bool) :
    SATLanguage bs ↔ Wire.degreeLanguage Planaric (binary bs).1 := by
  obtain ⟨d,_,e,_,v,_,h,_⟩ := restricted bs
  have ne : d ≠ [] := by intro a; have := v.1; simp [a] at this
  simpa [Wire.degreeLanguage,e,ne] using h

/-- An end-to-end reduction on bit strings. The certificate bound is in
the size of the unary output supplied to the verifier. -/
theorem reduction :
    (∃ P : Polynomial Nat, ∀ bs, (run bs).2 ≤ P.eval bs.length ∧
      (binary bs).2 ≤ P.eval bs.length) ∧
    ∀ bs, (SATLanguage bs ↔ UnaryHardness.Language (run bs).1) ∧
      (SATLanguage bs ↔ Wire.degreeLanguage Planaric (binary bs).1) ∧
      (SATLanguage bs ↔ ∃ w : List Bool, w.length ≤ 5*((run bs).1.length+1)^3 ∧
        UnaryHardness.check (run bs).1 w = true) := by
  obtain ⟨P,b⟩ := polynomial_work
  exact ⟨⟨P,fun bs => ⟨(b bs).1,(b bs).2.1⟩⟩,
    fun bs => ⟨unary_correct bs, binary_correct bs,
      (unary_correct bs).trans (UnaryHardness.positive_certificate _)⟩⟩

#print axioms compile_value
#print axioms compile_work
#print axioms polynomial_work
#print axioms restricted
#print axioms reduction

end Recognition.RevisionCost
