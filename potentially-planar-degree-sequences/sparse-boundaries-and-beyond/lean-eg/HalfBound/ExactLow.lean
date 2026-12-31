import HalfBound.Assembly
import HalfBound.ExactScreenRuntime

/-! Companion components in the finite construction. The first two
mixed blocks are checked as subgraphs of triangulations. The blocks of
six and eight fives use parallel two-edge paths on specified edges. -/
namespace HalfBound
open SparseBoundary Graph
open private antiprism from HalfBound.BetterLow

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

private theorem first_mixed : MPlan (extrasD 4 0 2 0) := by
  let H : Graph 6 := ⟨0x35ef⟩
  have p : (⟨0x75ef⟩ : Graph 6).Planar :=
    ContractionLayer6.known _ (Array.getElem_mem (xs := ContractionLayer6.graphs)
      (i := 0) (by decide))
  have hp : H.Planar := planar_subgraph_map p id (fun _ _ h => h) (by decide +kernel)
  refine ⟨_,?_,planaric_profile hp⟩
  change ((List.ofFn H.degree) : Multiset ℕ) =
    (([3,3,3,3,5,5] : List ℕ) : Multiset ℕ)
  exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem second_mixed : MPlan (extrasD 4 0 4 0) := by
  let H : Graph 8 := ⟨0xeca466f⟩
  have p : (⟨0xece4e6f⟩ : Graph 8).Planar :=
    ContractionLayer8.known _ (Array.getElem_mem (xs := ContractionLayer8.graphs)
      (i := 0) (by decide))
  have hp : H.Planar := planar_subgraph_map p id (fun _ _ h => h) (by decide +kernel)
  refine ⟨_,?_,planaric_profile hp⟩
  change ((List.ofFn H.degree) : Multiset ℕ) =
    (([3,3,3,3,5,5,5,5] : List ℕ) : Multiset ℕ)
  exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem six_fives : Planaric (List.replicate 3 2 ++ List.replicate 6 5) := by
  let H : Graph 6 := ⟨0x6faf⟩
  let E : List (Fin 6 × Fin 6) := [(0,1),(2,3),(4,5)]
  have hp : H.Planar :=
    ContractionLayer6.known _ (Array.getElem_mem (xs := ContractionLayer6.graphs)
      (i := 1) (by decide))
  have deg : List.ofFn (fun i => H.degree i + increments E i) =
      List.replicate 6 5 := by decide +kernel
  rw [← deg]
  exact expanded_planaric hp E (by decide +kernel)

private theorem eight_fives : Planaric (List.replicate 3 2 ++ List.replicate 8 5) := by
  let H : Graph 8 := ⟨0xece4e6f⟩
  let E : List (Fin 8 × Fin 8) := [(1,5),(3,6)]
  have hp : H.Planar :=
    ContractionLayer8.known _ (Array.getElem_mem (xs := ContractionLayer8.graphs)
      (i := 0) (by decide))
  have deg : List.ofFn (fun i => H.degree i + increments E i) =
      List.replicate 8 5 := by decide +kernel
  have g := expanded_planaric hp E (by decide +kernel)
  rw [deg] at g
  exact planaric_add_two g ⟨2,by simp,by decide⟩

private theorem dozens (n : ℕ) : Planaric (List.replicate (12*n) 5) := by
  induction n with
  | zero =>
    exact planaric_of_small_core ⟨⟨0⟩,fun i => Fin.elim0 i⟩ (by decide) (by decide)
  | succ n ih =>
    rw [Nat.mul_succ,List.replicate_add]
    exact planaric_append ih icosa

theorem low_completion
    (later : ∀ j : ℕ, 6≤j → j%6≠0 → MPlan (extrasD 0 0 (2*j) 2))
    (l j : ℕ) : MPlan (extrasD (2*l) 0 (2*j) (lowFee l j)) := by
  unfold lowFee
  split
  · rename_i hz
    rcases hz with ⟨rfl,hj⟩|⟨rfl,rfl|rfl⟩
    · refine ⟨_,?_,dozens (j/6)⟩
      simp [extrasD,Multiset.coe_replicate,show 12*(j/6)=2*j by omega]
    · exact first_mixed
    · exact second_mixed
  split
  · rename_i fail ok
    obtain ⟨rfl,large⟩ := ok
    exact later j large (by omega)
  split
  · rename_i _ fail ok
    obtain ⟨rfl,small⟩ := ok
    have g : Planaric (List.replicate 3 2 ++ List.replicate (2*j) 5) := by
      have : j=3 ∨ j=4 ∨ j=5 := by omega
      rcases this with rfl|rfl|rfl
      · exact six_fives
      · exact eight_fives
      · exact antiprism
    refine ⟨_,?_,g⟩
    simp only [extrasD,← Multiset.coe_add,Multiset.coe_replicate,Nat.mul_zero,
      Multiset.replicate_zero,add_zero,add_comm]
  · refine ⟨_,?_,better_low 4 (2*l) 0 (2*j) (by decide) (by omega)⟩
    simp only [extrasD,← Multiset.coe_add,Multiset.coe_replicate]
    ac_rfl

end HalfBound
