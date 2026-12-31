import RevisionFlow
import Augmentation

/-!
§3.1. Count both sides of the cut between low and high vertices. The
lower bound on low-low edges forces the high subgraph to attain Euler's
bound. Augmenting it on the same vertex set therefore leaves all degrees
unchanged, so its minimum degree is at least three.
-/
namespace Recognition.RevisionFlow
open Layers Reduction Wagner LeanPool.K5MinorFreeChoosability
variable {d : List Nat}

theorem induced_minimum (v : TableValid d) (M : Model d) (H : Finset Nat)
    (sub : H ⊆ Finset.range d.length) (large : 4 ≤ H.card)
    (tight : 6*H.card ≤ (∑ x ∈ H, (nb M H x).card) + 12) :
    (∑ x ∈ H, (nb M H x).card) + 12 = 6*H.card ∧
    ∀ x ∈ H, 3 ≤ (nb M H x).card := by
  classical
  let G : SimpleGraph H := {
    Adj := fun x y => M.edge x.val y.val
    symm := ⟨fun _ _ h => edge_sym M h⟩
    loopless := ⟨fun _ h => edge_ne M h rfl⟩ }
  let f : H → Fin d.length := fun x => ⟨x.val,Finset.mem_range.mp (sub x.property)⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  have planar : IsPlanar G := by
    have old := (planar_iff_rotation _).mp (EliminationResult.model_planar M v)
    apply isPlanar_of_minorModel old
    refine ⟨fun x => {f x},fun _ => Finset.singleton_nonempty _,?_,?_,?_⟩
    · intro x
      rw [←connSet_iff_induce_connected]
      simpa using connSet_singleton (toSimple (Transfer.graph M)) (f x)
    · intro x y ne
      simpa using inj.ne ne
    · intro x y h
      exact ⟨f x,by simp,f y,by simp,
        (toSimple_adj _ _ _).mpr ((Transfer.same_edges M (f x) (f y)).mp h)⟩
  have degree (x : H) : (nb M H x.val).card = G.degree x := by
    let e : ↥(nb M H x.val) ≃ {y : H // G.Adj x y} := {
      toFun := fun y => ⟨⟨y.val, ((mem_nb M).mp y.property).1⟩,((mem_nb M).mp y.property).2⟩
      invFun := fun y => ⟨y.val.val, (mem_nb M).mpr ⟨y.val.property,y.property⟩⟩
      left_inv := by intro; rfl
      right_inv := by intro; rfl }
    rw [← SimpleGraph.card_neighborSet_eq_degree,←Fintype.card_coe]
    exact Fintype.card_congr e
  have sum : (∑ x ∈ H, (nb M H x).card) = ∑ x : H, G.degree x := by
    rw [← Finset.sum_attach,Finset.attach_eq_univ]
    exact Finset.sum_congr rfl fun x _ => degree x
  obtain ⟨J,inc,m⟩ := Augment.exists_maximal G planar
  obtain ⟨R⟩ := m.1
  let _ : Nonempty H := Finset.card_pos.mp (by omega : 0 < H.card) |>.to_subtype
  obtain ⟨minJ,edges⟩ := Augment.maximal_tight R m (Augment.maximal_connected m)
    (by simpa [Nat.card_eq_fintype_card] using large)
  rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,
    Nat.card_eq_fintype_card,Fintype.card_coe] at edges
  have eqJ := J.sum_degrees_eq_twice_card_edges
  have le (x : H) (_ : x ∈ Finset.univ) : G.degree x ≤ J.degree x :=
    SimpleGraph.degree_le_of_le inc
  have upper := Finset.sum_le_sum le
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp (by omega)
  refine ⟨by omega,fun x hx => ?_⟩
  let u : H := ⟨x,hx⟩
  have bound := minJ u
  rw [Nat.card_eq_fintype_card] at bound
  change 3 ≤ (nb M H u.val).card
  rw [degree u,eq u (Finset.mem_univ _),← SimpleGraph.card_neighborSet_eq_degree]
  exact bound

theorem cross (M : Model d) (L H : Finset Nat) :
    (∑ x ∈ L, (nb M H x).card) = ∑ x ∈ H, (nb M L x).card := by
  classical
  simp only [nb,Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  exact if_congr ⟨edge_sym M,edge_sym M⟩ rfl rfl

theorem degree_sum (d : List Nat) :
    (∑ x ∈ Finset.range d.length, d[x]?.getD 0) = d.sum := by
  rw [Finset.sum_range,← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem euler (v : TableValid d) (M : Model d) (L Y : Finset Nat)
    (sub : L ⊆ Finset.range d.length) (tips : Y ⊆ L)
    (large : L.card + 4 ≤ d.length)
    (deg : ∀ x ∈ L, d[x]?.getD 0 = if x ∈ Y then 3 else 4)
    (lower : 2*(L.card-Y.card) ≤ ∑ x ∈ L, (nb M L x).card) :
    (∑ x ∈ L, (nb M L x).card) = 2*(L.card-Y.card) ∧
    (∀ x < d.length, x ∉ L → (nb M L x).card + 3 ≤ d[x]?.getD 0) := by
  let H := Finset.range d.length \ L
  have hs : H ⊆ Finset.range d.length := Finset.sdiff_subset
  have hc : H.card = d.length-L.card := by rw [Finset.card_sdiff_of_subset sub,Finset.card_range]
  have yc := Finset.card_le_card tips
  have ls : (∑ x ∈ L, d[x]?.getD 0) = Y.card*3 + (L.card-Y.card)*4 := by
    rw [Finset.sum_congr rfl deg,Finset.sum_ite,Finset.sum_const,Finset.sum_const,
      Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr tips,Finset.filter_notMem_eq_sdiff,
      Finset.card_sdiff_of_subset tips,smul_eq_mul,smul_eq_mul]
  have split (S : Finset Nat) (hs : S ⊆ Finset.range d.length) :
      (∑ x ∈ S, (nb M H x).card) + (∑ x ∈ S, (nb M L x).card) =
        ∑ x ∈ S, d[x]?.getD 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => high_card M L sub (Finset.mem_range.mp (hs hx)))
  have total : (∑ x ∈ H, d[x]?.getD 0) + (∑ x ∈ L, d[x]?.getD 0) + 12 =
      6*d.length := by
    rw [Finset.sum_sdiff sub,degree_sum,v.2.1]
  have cl := split L sub
  have ch := split H hs
  rw [cross M L H] at cl
  obtain ⟨upper,minH⟩ := induced_minimum v M H hs (by omega) (by omega)
  refine ⟨by omega,fun x hx h => ?_⟩
  have h₁ := minH x (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hx,h⟩)
  have h₂ : (nb M H x).card + (nb M L x).card = d[x]?.getD 0 := high_card M L sub hx
  omega

end Recognition.RevisionFlow

#print axioms Recognition.RevisionFlow.euler
