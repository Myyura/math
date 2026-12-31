import DirectSearch
import DirectMeter
import DirectPin
import DirectPieces
import DirectMatch

/-! Construct a postorder directly from one decoded word and the
incidence graph of its abstract record. The independent prefix check
also applies to malformed records. -/
namespace Recognition.DirectSchedule
open PlanarDegrees.Frontier (words word_count)
open QuotientDP ElementaryCompare ElementaryCoverage
open AlgorithmCost ElementaryCost

def pieces (C : MarkedPlane.View) (t : State n) :=
  DirectPieces.pieces (StateIncidence.graph t)
    (fun i => DirectPin.locate C ((StateIncidence.names t).get i)) (DirectSites.strand C)

def attempt (t : State n) (bits : List Bool) : Option (Equiv.Perm (Fin (orderSize t))) :=
  if bits = [] then
    if orderSize t = 0 then some (Equiv.refl _) else none
  else
    match MarkedPlane.decode bits with
    | none => none
    | some C => DirectMatch.checked (budget n) (width n) (pattern t)
        (DirectSites.host C) (pieces C t)

theorem attempt_empty (t : State n) (z : orderSize t = 0) :
    attempt t [] = some (Equiv.refl _) := by
  rw [attempt,ite_eq_left rfl,ite_eq_left z]

theorem attempt_decode (t : State n) {bits C} (ne : bits ≠ [])
    (h : MarkedPlane.decode bits = some C) :
    attempt t bits = DirectMatch.checked (budget n) (width n) (pattern t)
      (DirectSites.host C) (pieces C t) := by
  simp only [attempt,ite_eq_right ne,h]

theorem attempt_cert (t : State n) (p : Equiv.Perm (Fin (orderSize t))) {bits : List Bool}
    (hit : attempt t bits = some p) :
    orderSize t ≤ budget n ∧ LayoutSearch.Narrow (pattern t) (width n) p := by
  by_cases emp : bits = []
  · have z : orderSize t = 0 := by
      by_contra non
      rw [emp,attempt,ite_eq_left rfl,ite_eq_right non] at hit
      contradiction
    refine ⟨by omega,fun j => ?_⟩
    exact False.elim (by have := j.isLt;omega)
  cases decode : MarkedPlane.decode bits with
  | none => simp [attempt,emp,decode] at hit
  | some C =>
    rw [attempt_decode t emp decode] at hit
    refine ⟨?_,DirectMatch.checked_sound hit⟩
    unfold DirectMatch.checked at hit
    split at hit
    · rename_i size; exact size.1
    · contradiction

/-- A fixed polynomial charge covers decoding, locating the pieces and
checking the resulting order. The extra fee uses the actual auxiliary
graph and the trace of its separator computation, even on rejected words. -/
def trial (t : State n) (bits : List Bool) : Nat :=
  if bits = [] then localFee n
  else
    match MarkedPlane.decode bits with
    | none => localFee n
    | some C =>
      if orderSize t ≤ budget n ∧ (DirectSites.ids C).length ≤ budget n then
        localFee n + DirectWork.work (DirectPlan.edge (DirectSites.host C))
          (List.range (DirectSites.ids C).length)
      else localFee n

theorem trial_bound (t : State n) (bits : List Bool) : Fits n 110001 (trial t bits) := by
  have setup := DirectMeter.setup n
  have base : Fits n 110001 (localFee n) := widen setup (by decide)
  unfold trial
  split
  · exact base
  · cases h : MarkedPlane.decode bits with
    | none => exact base
    | some C =>
      simp only
      split
      · rename_i cap
        exact widen (setup.plus (DirectMeter.plan_bound (DirectSites.host C) n cap.2)) (by decide)
      · exact base

theorem word_bound (n : Nat) : Fits n 268402 (words (BoundaryState.cutoff n)).length := by
  have cap : BoundaryState.cutoff n + 1 ≤ 268402*(n.sqrt+1) := by
    have sq : (220^2*n).sqrt < 220*(n.sqrt+1) :=
      Nat.sqrt_lt.mpr (by nlinarith [Nat.lt_succ_sqrt n])
    unfold BoundaryState.cutoff
    omega
  have words_le : (words (BoundaryState.cutoff n)).length ≤ 2^(BoundaryState.cutoff n+1) := by
    rw [←word_count]
    omega
  exact words_le.trans (Nat.pow_le_pow_right (by decide) cap)

end Recognition.DirectSchedule
