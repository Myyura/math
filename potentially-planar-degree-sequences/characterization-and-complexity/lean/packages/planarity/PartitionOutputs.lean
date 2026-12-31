import ListingResult
import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-! The partition lower bound in Corollary 4.3. Start with an edge.
For each positive part a, give a current leaf a new neighbours. The leaf
then has degree a+1. Sorting the result loses no information about the
partition. This proves the bound without needing a Prüfer decoder. -/
namespace Recognition.PartitionOutputs
open SparseBoundary

/-- Degree lists obtained by attaching leaves to a single edge.
The permutation step allows any existing vertex to receive the next leaf. -/
inductive Growth : List ℕ → Prop where
  | edge : Growth [1, 1]
  | add {k : ℕ} {ds} : Growth (k :: ds) → Growth (1 :: (k+1) :: ds)
  | perm {d e} : Growth d → d.Perm e → Growth e

theorem Growth.planar {ds} (h : Growth ds) : Planaric ds := by
  induction h with
  | edge => exact Enumeration.star_planaric 1
  | add _ ih =>
    have leaf := planaric_attach_leaf ih 0
    rw [List.ofFn_succ] at leaf
    simpa using leaf
  | perm _ p ih => exact (planaric_perm p).mp ih

private theorem bunch {l : List ℕ} (h : Growth (1 :: l)) (a : ℕ) :
    Growth ((a+1) :: (List.replicate a 1 ++ l)) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    exact (Growth.add ih).perm (List.Perm.swap _ _ _)

def degrees (xs : List ℕ) :=
  xs.map Nat.succ ++ List.replicate (xs.sum + 2 - xs.length) 1

private theorem enough {xs : List ℕ} (pos : ∀ a ∈ xs, 0 < a) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := pos a (.head _)
    have k := ih (fun b m => pos b (.tail _ m))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem grow {xs : List ℕ} (pos : ∀ a ∈ xs, 0 < a) : Growth (degrees xs) := by
  induction xs with
  | nil => exact .edge
  | cons a xs ih =>
    have tail : ∀ b ∈ xs, 0 < b := fun b m => pos b (.tail _ m)
    have le := enough tail
    let z := xs.sum+1-xs.length
    have old := ih tail
    rw [degrees,show xs.sum+2-xs.length = z+1 by unfold z; omega,
      List.replicate_succ] at old
    have step := bunch (old.perm List.perm_middle) a
    rw [degrees,List.map_cons,List.cons_append,List.sum_cons,List.length_cons,
      show a+xs.sum+2-(xs.length+1)=a+z by unfold z; omega,List.replicate_add]
    apply step.perm
    apply List.Perm.cons
    rw [←List.append_assoc,←List.append_assoc]
    exact List.perm_append_comm.append_right _

noncomputable def row {m : ℕ} (p : Nat.Partition m) :=
  (degrees p.parts.toList).mergeSort (· ≥ ·)

theorem output {m : ℕ} (p : Nat.Partition m) :
    Growth (row p) ∧ row p ∈ Listing.listAll (m+2) := by
  have pos : ∀ a ∈ p.parts.toList, 0 < a :=
    fun _ h => p.parts_pos (Multiset.mem_toList.mp h)
  have perm := List.mergeSort_perm (degrees p.parts.toList) (· ≥ ·)
  have tree := (grow pos).perm perm.symm
  refine ⟨tree, (Listing.listAll_spec ..).mpr ⟨?_, List.pairwise_mergeSort' _ _,tree.planar⟩⟩
  have le := enough pos
  rw [row,perm.length_eq,degrees,List.length_append,List.length_map,List.length_replicate]
  have sum := (Multiset.sum_toList p.parts).trans p.parts_sum
  omega

private def recover (l : List ℕ) :=
  (l.map Nat.pred).filter (fun i => decide (0 < i))

private theorem recover_degrees {xs : List ℕ} (pos : ∀ a ∈ xs, 0 < a) :
    recover (degrees xs) = xs := by
  simp [recover,degrees,List.map_map,Function.comp_def,
    List.filter_eq_self.mpr (fun i hi => decide_eq_true (pos i hi))]

theorem row_injective (m : ℕ) : Function.Injective (@row m) := by
  intro p q equal
  have h (a : Nat.Partition m) : (recover (row a)).Perm a.parts.toList := by
    have e : (recover (row a)).Perm (recover (degrees a.parts.toList)) :=
      ((List.mergeSort_perm _ _).map _).filter _
    rwa [recover_degrees (fun _ t => a.parts_pos (Multiset.mem_toList.mp t))] at e
  have eq := (h p).symm.trans (equal.symm ▸ h q : (recover (row p)).Perm q.parts.toList)
  apply Nat.Partition.ext
  simpa using (Multiset.coe_eq_coe.mpr eq)

theorem lower (m : ℕ) :
    Fintype.card (Nat.Partition m) ≤ (Listing.listAll (m+2)).length := by
  have c := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Nat.Partition m)))
    (t := (Listing.listAll (m+2)).toFinset) row
    (fun a _ => List.mem_toFinset.mpr (output a).2) (row_injective m).injOn
  have nd : (Listing.listAll (m+2)).Nodup := Listing.no_duplicates ..
  rw [Finset.card_univ,List.toFinset_card_of_nodup nd] at c
  exact c

/-- Only the transfer to the fast implementation uses the separator theorem. -/
theorem enumerated (sep : SeparatorInput.WeightedPlanarSeparator) (m : ℕ) :
    Fintype.card (Nat.Partition m) ≤ (ListingResult.enumerate (m+2)).1.length := by
  rw [ListingResult.reference sep]
  exact lower m

end Recognition.PartitionOutputs
