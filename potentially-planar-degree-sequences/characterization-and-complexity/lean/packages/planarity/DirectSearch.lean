import ElementaryCost
import DirectMatch

/-! A realization search with a per-record postorder. A missing order
excludes that record during preprocessing. Every comparison on the filtered
catalogue therefore uses the homomorphism routine. -/
namespace Recognition.DirectSearch
open SparseBoundary QuotientDP PlanarDegrees.Topology PlanarDegrees.Frontier Witness

abbrev Schedule (n : Nat) :=
  (t : State n) → Option (Equiv.Perm (Fin (ElementaryCompare.orderSize t)))

def keep (schedule : Schedule n) (t : State n) := (schedule t).isSome

def catalogue (ds : List Nat) (schedule : Schedule ds.length) :=
  (ShortBoundary.catalogue ds).filter (keep schedule)

theorem catalogue_length (ds : List Nat) (schedule : Schedule ds.length) :
    (catalogue ds schedule).length ≤ (ShortBoundary.catalogue ds).length :=
  List.length_filter_le ..

def compareWith (schedule : Schedule n) (x t : State n) : Bool :=
  match schedule t with
  | some p => DirectMatch.compare x t p
  | none => StateIncidence.compare x t

theorem compareWith_correct (schedule : Schedule n) (x t : State n) :
    compareWith schedule x t = true ↔ Same x t := by
  unfold compareWith
  split
  next p _ => exact DirectMatch.compare_correct x t p
  next => exact StateIncidence.compare_iff x t

theorem catalogue_branch (ds : List Nat) (schedule : Schedule ds.length)
    (x t : State ds.length) (entry : t ∈ catalogue ds schedule) :
    ∃ p, schedule t = some p ∧ compareWith schedule x t = DirectMatch.compare x t p := by
  obtain ⟨p,hit⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp entry).2
  exact ⟨p,hit,by simp [compareWith,hit]⟩

def find : (ds : List Nat) → Schedule ds.length → Option (Graph ds.length)
  | [], _ => Certificate.findRealization []
  | x::ds, schedule =>
    let n := ds.length+1
    if 6*n < (x::ds).sum then none
    else if n < 4 then Certificate.findRealization (x::ds)
    else WitnessTable.realize (compareWith schedule) (catalogue (x::ds) schedule) (x::ds) (2*n-5)

theorem find_sound (ds : List Nat) (schedule : Schedule ds.length) (G : Graph ds.length)
    (hit : find ds schedule = some G) : G.Planar ∧ G.Realizes ds := by
  cases ds with
  | nil => exact (Certificate.findRealization_sound hit).symm
  | cons x ds =>
    simp only [find] at hit
    split at hit
    · contradiction
    · split at hit
      · exact (Certificate.findRealization_sound hit).symm
      · exact WitnessTable.realize_sound _ _ _ _ _ (by omega) hit

/-- The completeness obligation is precisely the coverage of an accepting
path by records whose computed orders passed the width test. -/
def Ready (x : Nat) (ds : List Nat) (schedule : Schedule (x::ds).length) : Prop :=
  ∀ {f} (C : ClosedTrace ds.length f), f+1+4 = 2*(ds.length+1) →
    (witnessDegrees C).Perm (x::ds) →
    ∃ t : State (ds.length+1), Table.Path Same (catalogue (x::ds) schedule)
      (successors (f+1)) (start ((x::ds : List Nat) : Multiset Nat)) (f+1) t ∧
      finished (f+1) t

theorem find_iff (x : Nat) (ds : List Nat) (schedule : Schedule (x::ds).length)
    (ready : Ready x ds schedule) : (find (x::ds) schedule).isSome ↔ Planaric (x::ds) := by
  constructor
  · intro h
    obtain ⟨G,hit⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨planar,deg⟩ := find_sound _ _ _ hit
    exact ⟨G,deg,planar⟩
  · intro yes
    have sumBound := MainResult.volume yes
    change (x::ds).sum ≤ 6*(ds.length+1) at sumBound
    simp only [find,ite_eq_right (Nat.not_lt.mpr sumBound)]
    split
    · exact (Certificate.findRealization_iff _).mpr yes
    · obtain ⟨f,r,valid⟩ := (Augment.face_certificate_iff x ds (by omega)).mp yes
      obtain ⟨_,count,_,C,degrees,_⟩ := TraceCheck.verify_sound _ r valid
      obtain ⟨s,path,done⟩ := ready C count degrees
      obtain ⟨G,hit,_,_⟩ := WitnessTable.realize_of_path (compareWith schedule)
        (compareWith_correct _) (catalogue (x::ds) schedule) (x::ds) f s count path done
      have fEq : 2*(ds.length+1)-5=f := by omega
      rw [fEq,hit]
      rfl

end Recognition.DirectSearch
