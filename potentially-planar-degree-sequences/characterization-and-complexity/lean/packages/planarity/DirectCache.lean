import DirectSchedule

/-! Precompute one postorder from each decoded boundary word. The boundary
key omits the three scalar fields, so looking it up does not depend on the
target multiset or on a history. Different words with the same key may give
different orders. Any saved order is checked on that exact key. -/
namespace Recognition.DirectCache
open PlanarDegrees.Frontier (words words_spec)
open QuotientDP ElementaryCompare ElementaryCoverage AlgorithmCost
open ElementaryCost (localFee widen)
open DirectSchedule (attempt trial word_bound trial_bound)

def bare (t : State n) : State n := { t with remaining := 0, used := 0, faces := 0 }

structure Entry (n : Nat) where
  state : State n
  perm : Equiv.Perm (Fin (orderSize state))

def prepare (n : Nat) (bits : List Bool) : Option (Entry n) :=
  (BoundaryState.decode n bits 0 0 0).bind fun s =>
    (attempt s bits).map fun p => ⟨s,p⟩

def table (n : Nat) :=
  (words (BoundaryState.cutoff n)).filterMap (prepare n)

private def select (s : State n) (r : Entry n) :
    Option (Equiv.Perm (Fin (orderSize s))) :=
  if h : r.state = s then some (h ▸ r.perm) else none

def lookup (rows : List (Entry n)) (t : State n) : Option (Equiv.Perm (Fin (orderSize t))) :=
  rows.findSome? (select (bare t))

def schedule (n : Nat) : DirectSearch.Schedule n :=
  let rows := table n
  lookup rows

/-- Erasing the global fields commutes with decoding. The incidence graph
and the order computation use only the remaining boundary data. -/
theorem decode_bare (n : Nat) (bits : List Bool) (rem : Multiset Nat) (used faces : Nat) :
    BoundaryState.decode n bits 0 0 0 =
      (BoundaryState.decode n bits rem used faces).map bare := by
  unfold BoundaryState.decode
  by_cases emp : bits = []
  · rw [ite_eq_left emp,ite_eq_left emp]; rfl
  rw [ite_eq_right emp,ite_eq_right emp]
  cases MarkedPlane.decode bits with
  | none => rfl
  | some C =>
    simp only [Option.bind_some,BoundaryState.fromView]
    split <;> rfl

theorem hit (t : State n) {bits : List Bool} {p : Equiv.Perm (Fin (orderSize t))}
    (short : bits.length ≤ BoundaryState.cutoff n) (eq : attempt t bits = some p)
    (code : BoundaryState.decode n bits t.remaining t.used t.faces = some t) :
    DirectSearch.keep (schedule n) t = true := by
  have saved : prepare n bits = some ⟨bare t,p⟩ := by
    rw [prepare,decode_bare n bits t.remaining t.used t.faces,code]
    exact Option.map_eq_some_iff.mpr ⟨p,eq,rfl⟩
  have present : (⟨bare t,p⟩ : Entry n) ∈ table n :=
    List.mem_filterMap.mpr ⟨bits,(words_spec ..).mpr short,saved⟩
  change ((table n).findSome? (select (bare t))).isSome = true
  rw [List.isSome_findSome?,List.any_eq_true]
  exact ⟨_,present,by simp [select]; rfl⟩

private theorem saved_cert {e : Entry n} (mem : e ∈ table n) :
    orderSize e.state ≤ budget n ∧
      LayoutSearch.Narrow (pattern e.state) (width n) e.perm := by
  obtain ⟨bits,_,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨t,_,res⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp res
  exact DirectSchedule.attempt_cert t p h

private theorem selected_cert (s : State n) (p : Equiv.Perm (Fin (orderSize s)))
    (ok : (table n).findSome? (select s) = some p) :
    orderSize s ≤ budget n ∧ LayoutSearch.Narrow (pattern s) (width n) p := by
  obtain ⟨⟨v,q⟩,mem,h⟩ := List.exists_of_findSome?_eq_some ok
  by_cases same : v = s
  · subst v
    have eq : q = p := by simpa [select] using h
    subst p
    exact saved_cert (e := ⟨s,q⟩) mem
  · simp [select,same] at h

theorem cert (t : State n) (p : Equiv.Perm (Fin (orderSize t))) (ok : schedule n t = some p) :
    orderSize t ≤ budget n ∧ LayoutSearch.Narrow (pattern t) (width n) p :=
  selected_cert (bare t) p ok

/-- Include failed decodes; successful decodes charge the separator
search on the auxiliary graph of the same word. -/
def charge (n : Nat) (bits : List Bool) : Nat :=
  match BoundaryState.decode n bits 0 0 0 with
  | none => localFee n
  | some s => trial s bits

def creation (n : Nat) : Nat :=
  ((words (BoundaryState.cutoff n)).map (charge n)).sum

/-- A conservative upper bound charges full table construction and a
full sequential scan on every probe, even when the table is shared. -/
def fee (_t : State n) : Nat := creation n + (table n).length * localFee n

theorem size (n : Nat) : Fits n 268402 (table n).length :=
  (List.length_filterMap_le ..).trans (word_bound n)

theorem creation_bound (n : Nat) : Fits n 378403 (creation n) := by
  let cap := 2^(110001*(n.sqrt+1))
  have cap_fits : Fits n 110001 cap := Nat.le_refl _
  have bound : creation n ≤ (words (BoundaryState.cutoff n)).length * cap := by
    unfold creation
    have h := List.sum_le_length_nsmul ((words (BoundaryState.cutoff n)).map (charge n)) cap (by
      intro y hy
      obtain ⟨bits,_,rfl⟩ := List.mem_map.mp hy
      unfold charge
      cases BoundaryState.decode n bits 0 0 0 with
      | none => exact widen (DirectMeter.setup n) (show 10096 ≤ 110001 by decide)
      | some s => exact trial_bound s bits)
    simpa only [List.length_map,smul_eq_mul] using h
  exact bound.trans (widen ((word_bound n).prod cap_fits) (by decide))

theorem fee_bound (t : State n) : Fits n 500000 (fee t) :=
  widen ((creation_bound n).plus ((size n).prod (DirectMeter.setup n))) (by decide)

end Recognition.DirectCache
