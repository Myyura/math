import DirectPlan
import ElementaryCompare

/-! Check the computed postorder against the incidence pattern itself.
Thus even a spurious decoded record is used only with a certified narrow
order. The candidate needs no auxiliary drawing. -/
namespace Recognition.DirectMatch
open StateIso MinorWidth QuotientDP ElementaryCompare

/-- Test every nonempty prefix. The empty prefix has no external neighbours. -/
def fits (A : Colored n) (w : Nat) (p : Equiv.Perm (Fin n)) : Bool :=
  (List.finRange n).all fun j =>
    decide ((LayoutSearch.boundary A (LayoutSearch.initial p j)).card ≤ w)

theorem fits_iff (A : Colored n) (w : Nat) (p : Equiv.Perm (Fin n)) :
    fits A w p = true ↔ LayoutSearch.Narrow A w p := by
  simp [fits, List.all_eq_true, LayoutSearch.Narrow]

def checked (budget w : Nat) (A : Colored n) (H : Colored m)
    (pieces : Fin n → Finset (Fin m)) : Option (Equiv.Perm (Fin n)) :=
  if n ≤ budget ∧ m ≤ budget then
    (DirectPlan.plan H pieces).filter (fits A w)
  else none

theorem checked_sound {A : Colored n} {H : Colored m}
    {pieces : Fin n → Finset (Fin m)} {p : Equiv.Perm (Fin n)}
    (ok : checked budget w A H pieces = some p) : LayoutSearch.Narrow A w p := by
  unfold checked at ok
  split at ok
  · exact (fits_iff ..).mp (Option.filter_eq_some_iff.mp ok).2
  · contradiction

theorem checked_spec {A : Colored n} {H : Colored m} (M : Model A H c)
    (sep : Outline.Separators (List.range m) (adjacency H) (fun _ => 1))
    (size : n ≤ budget) (cap : m ≤ budget) (room : c*(28*(m.sqrt+1)) ≤ w) :
    ∃ p, checked budget w A H M.pieces = some p := by
  obtain ⟨p,hit,narrow⟩ := DirectPlan.plan_spec M sep
  have fit := (fits_iff A w p).mpr (fun j => (narrow j).trans room)
  exact ⟨p,by simp [checked,size,cap,hit,fit]⟩

/-- Relabel the catalogue pattern in its saved postorder, then count maps
in the natural order of the relabelled graph. -/
def compare (x t : State n) (p : Equiv.Perm (Fin (orderSize t))) : Bool :=
  decide (orderSize t = orderSize x) &&
  decide (t.remaining = x.remaining ∧ t.used = x.used ∧ t.faces = x.faces) &&
  BagHom.compare (relabel (pattern t) p) (pattern x) (List.finRange _)

theorem compare_correct (x t : State n) (p : Equiv.Perm (Fin (orderSize t))) :
    compare x t p = true ↔ Same x t := by
  have swap : Same t x ↔ Same x t := ⟨equivalence.symm,equivalence.symm⟩
  rw [←swap,StateIncidence.same_iff]
  simp only [compare,Bool.and_eq_true,decide_eq_true_eq,BagHom.compare_correct _ _ (List.Perm.refl _),
    relabel_iff,pattern,SparseCompare.graph_iff,and_assoc]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨f,_,_⟩ := (SparseCompare.graph_iff _ _).mpr h.2.2.2
    exact ⟨by simpa using Fintype.card_congr f,h⟩

end Recognition.DirectMatch
