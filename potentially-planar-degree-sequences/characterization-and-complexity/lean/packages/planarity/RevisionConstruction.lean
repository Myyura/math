import RevisionRealize

/-! Forward half of Lemma 3.1. The strips supply four matchings. Their
caps supply the four others.  The marker indices are reassigned separately
for each colour, without changing the shared sphere model. -/
namespace Recognition.RevisionConstruction
open Reduction RevisionBase Plan SourceMap SourceBridge Layers RevisionMatching EliminationResult
variable {I : Instance} {P : Plan I}

/-- For two lists of equal size it suffices to index adjacent pairs by
as many objects, hitting every element on each side. -/
private theorem realize_class (h : Valid I) {adj : Nat → Nat → Prop}
    {c : Nat} (hc : c < 8) {α : Type} [Fintype α] (sz : Fintype.card α = width I c)
    (f g : α → Nat)
    (lf : ∀ x, left I c ≤ x → x < left I c + width I c → ∃ i, f i = x)
    (rg : ∀ y, right I c ≤ y → y < right I c + width I c → ∃ i, g i = y)
    (edges : ∀ i, adj (f i) (g i)) :
    Matched adj (matchingClass (inst I h) c) := by
  classical
  let l := matchingClass (inst I h) c
  have ln : l.length = width I c := by
    simpa [l,group] using congrArg List.length (class_edges I h hc)
  have nd : l.Nodup := by
    apply List.Nodup.of_map (endpoint false)
    change (Side (inst I h) c false).Nodup
    rw [left_side _ _ hc]
    exact List.nodup_range' _
  let num : ↥l.toFinset ≃ α :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe,List.toFinset_card_of_nodup nd,ln,sz])
  let pick (k : α → Nat) (m : Mark) :=
    if a : m ∈ l.toFinset then k (num ⟨m,a⟩) else 0
  have perm (k : α → Nat) (b : Nat) (sur : ∀ x, b ≤ x → x < b + width I c → ∃ i, k i = x) :
      (l.map (pick k)).Perm (List.range' b (width I c)) := by
    apply List.Perm.symm
    apply List.Subperm.perm_of_length_le _ (by simp [ln])
    apply (List.nodup_range' _).subperm
    intro x hx
    obtain ⟨i,rfl⟩ := sur x (List.mem_range'_1.mp hx).1 (List.mem_range'_1.mp hx).2
    obtain ⟨⟨m,hm⟩,rfl⟩ := num.surjective i
    exact List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,by simp only [pick,dite_eq_left hm]⟩
  refine ⟨pick f,pick g,?_,?_,?_⟩
  · change (l.map _).Perm (Side (inst I h) c false)
    rw [left_side _ _ hc]; exact perm _ _ lf
  · change (l.map _).Perm (Side (inst I h) c true)
    rw [right_side _ _ hc]; exact perm _ _ rg
  · intro m hm
    have ha : m ∈ l.toFinset := List.mem_toFinset.mpr hm
    simp only [pick,dite_eq_left ha]
    exact edges _

theorem Plan.cut_card (P : Plan I) : Fintype.card P.Cut = width I 0 := by
  have sz := Fintype.card_congr P.number
  simp only [UnitPos,Fintype.card_sigma,Fintype.card_fin] at sz
  simp only [Cut,Fintype.card_sigma,Fintype.card_fin,Finset.sum_add_distrib,sz]
  simp [width, Place,Nat.mul_comm,Nat.add_comm]

theorem Plan.src_covers (P : Plan I) (v : Nat)
    (a : left I 0 ≤ v) (b : v < left I 0 + width I 0) : ∃ k, P.src k = v := by
  simp only [left,width] at a b
  by_cases h : v < startX0 I
  · obtain ⟨i,rfl⟩ := (P.a_range _).mpr ⟨a,h⟩
    exact ⟨⟨i,0⟩,rfl⟩
  · obtain ⟨⟨i,j⟩,rfl⟩ := (P.x_range 0 v).mpr (by simp [offset,startX0] at *; omega)
    exact ⟨⟨i,j.succ⟩,by simp [src]⟩

theorem Plan.dst_covers (P : Plan I) (v : Nat)
    (a : right I 0 ≤ v) (b : v < right I 0 + width I 0) : ∃ k, P.dst k = v := by
  simp only [right,width] at a b
  by_cases h : v < startY I
  · obtain ⟨⟨i,j⟩,rfl⟩ := (P.x_range 1 v).mpr ⟨a,h⟩
    exact ⟨⟨i,j.castSucc⟩,by simp [dst]⟩
  · obtain ⟨i,rfl⟩ := (cap_range I v).mpr (by unfold startX2 startY at *; omega)
    exact ⟨⟨i,Fin.last _⟩,by simp [dst]⟩

namespace Tower
variable (T : Tower P) (hb : P.balanced) (B : Bridge T.final)

theorem all_pairs (h : Valid I) : Matches (inst I h) (T.model hb B).edge := by
  intro c hc
  change c < 8 at hc
  have units : Fintype.card P.UnitPos = mass I :=
    (Fintype.card_congr P.number).trans (Fintype.card_fin _)
  have small (t : Fin 4) (u : P.UnitPos) : P.x t u < s I := by
    have := P.x_bounds t u; have := positions (I := I); omega
  have caps (i : Place I) : cap i < s I := by
    have := cap_bounds i; have := positions (I := I); omega
  have yr (t : Fin 3) (j : Nat) (hj : j < 8) (l : left I j = startY I + t.val * I.bins)
      (r : right I j = startR I) (w : width I j = I.bins) :
      Matched (T.model hb B).edge (matchingClass (inst I h) j) := by
    refine realize_class h hj ((Fintype.card_fin I.bins).trans w.symm)
      (fun u => cap (u,t)) root ?_ ?_ ?_
    · intro x a b
      rw [l] at a; rw [l,w] at b
      exact (cover (Equiv.refl (Fin I.bins)) _ _).mpr ⟨a,b⟩
    · intro y a b
      rw [r] at a; rw [r,w] at b
      exact (cover (Equiv.refl (Fin I.bins)) _ _).mpr ⟨a,b⟩
    · intro u
      exact T.lift_edge hb B (caps _) (root_bounds _).2
        (.inr (T.poles (u,t) ((P.mem_tail _ _).mpr (.inr rfl))).1)
  have H : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine realize_class h hc P.cut_card P.src P.dst P.src_covers P.dst_covers ?_
    intro k
    have pos := positions (I := I)
    have u : P.src k < s I := by
      unfold src
      split
      · have := P.a_bounds k.1; omega
      · exact small _ _
    have v : P.dst k < s I := by
      unfold dst
      split
      · exact small _ _
      · exact caps _
    exact T.lift_edge hb B u v (.inl (T.step _ (P.join k)))
  · exact realize_class h hc units (P.x 1) (P.x 2)
      (fun _ a b => (P.x_range 1 _).mpr ⟨a,b⟩)
      (fun _ a b => (P.x_range 2 _).mpr ⟨a,b⟩)
      (fun u => T.lift_edge hb B (small _ _) (small _ _) (.inl (T.step _ (P.internal u).1)))
  · exact realize_class h hc units (P.x 2) (P.x 3)
      (fun _ a b => (P.x_range 2 _).mpr ⟨a,b⟩)
      (fun _ a b => (P.x_range 3 _).mpr ⟨a,b⟩)
      (fun u => T.lift_edge hb B (small _ _) (small _ _) (.inl (T.step _ (P.internal u).2.1)))
  · exact realize_class h hc units (P.x 0) (P.x 3)
      (fun _ a b => (P.x_range 0 _).mpr ⟨a,b⟩)
      (fun _ a b => (P.x_range 3 _).mpr ⟨a,b⟩)
      (fun u => T.lift_edge hb B (small _ _) (small _ _) (.inr (T.step _ (P.internal u).2.2)))
  · have sz : Fintype.card (Place I) = width I 4 := by simp [Place,width,Nat.mul_comm]
    refine realize_class h hc sz cap P.item
      (fun _ a b => (cap_range I _).mpr ⟨a,b⟩)
      (fun _ a b => (P.item_range _).mpr ⟨a,b⟩) ?_
    intro i
    have := P.item_bounds i
    have := positions (I := I)
    exact T.lift_edge hb B (caps _) (by omega)
      (.inr (T.poles i ((P.mem_tail _ _).mpr (.inr rfl))).2)
  · exact yr 0 _ hc (by simp [left]) rfl rfl
  · exact yr 1 _ hc (by simp [left]) rfl rfl
  · exact yr 2 _ hc (by simp [left]) rfl rfl

end Tower

/-- The forward direction of Lemma 3.1, including the stacked witness. -/
theorem forward (I : Instance) (h : Valid I) (p : ThreePartition I) :
    ∃ S : Model (q I), StackedMap S.map ∧ Matches (inst I h) S.edge := by
  obtain ⟨P,hb⟩ := Plan.of_partition h p
  obtain ⟨T⟩ := tower P
  obtain ⟨B⟩ := stacked_bridge T.fourth.stacked
  exact ⟨T.model hb B,B.origin,T.all_pairs hb B h⟩

#print axioms forward

end Recognition.RevisionConstruction
