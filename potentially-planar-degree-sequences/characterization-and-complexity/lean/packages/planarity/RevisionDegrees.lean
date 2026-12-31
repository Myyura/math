import RevisionFrame

/-! The three charges at each chosen corner are one root, two items and
one start. The computation is by bin and still holds for unequal bin sums. -/
namespace Recognition.RevisionConstruction.Frame
open Reduction RevisionBase SourceMap Plan
variable {I : Instance} {P : Plan I} (F : Frame P)

private def cost (f : Face) (v : Nat) := if f.hit v then 1 else 0

private theorem degree {α : Type} [Fintype α] {M N f} {x : α → Nat}
    (B : Batch M N f (once x) Finset.univ) (v) (hv : M.vertex v) :
    (N.neighbors v).length = (M.neighbors v).length + ∑ i, cost (f i) v := by
  rw [B.degree _ hv]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [once,increment,cost,Face.hit,List.length_cons,List.length_nil]
  split_ifs <;> simp_all

theorem starts_root (r : Fin I.bins) : (F.starts.neighbors (root r)).length = 9 := by
  have pos := positions (I := I)
  have hr := root_bounds r
  have a (i : Place I) : cost (pocket i) (root r) = if i.1 = r then 1 else 0 := by
    have iff : (pocket i).hit (root r) ↔ i.1 = r := by
      constructor
      · intro h
        exact root_inj ((open_pocket _ _ h).resolve_left (by omega)).symm
      · rintro e
        apply Or.inr; apply Or.inr
        simp [pocket,apply_ite Face.c,e]
    simp [cost,iff]
  have b (i : Place I) : cost (startFace P i) (root r) = if i.1 = r then 1 else 0 := by
    have c := low_corner i
    have d := P.item_bounds i
    have eq : (root r = root i.1) ↔ i.1 = r := by rw [root_inj.eq_iff,eq_comm]
    simp [cost,startFace,Face.hit,eq,show root r ≠ corner i by omega,
      show root r ≠ P.item i by omega]
  rw [degree F.third _ ((F.items_mem _).mpr (by omega)),
      degree F.second _ ((F.roots_mem _).mpr (by omega)), F.first.three]
  simp only [Fintype.sum_prod_type,a,b,Fin.sum_univ_three,Finset.sum_add_distrib]
  simp

theorem starts_item (i : Place I) : (F.starts.neighbors (P.item i)).length = 4 := by
  have pos := positions (I := I)
  have hi := P.item_bounds i
  have b (j : Place I) : cost (startFace P j) (P.item i) = if i = j then 1 else 0 := by
    have := low_corner j
    have := root_bounds j.1
    simp [cost,startFace,Face.hit,P.item_inj.eq_iff, show P.item i ≠ corner j by omega,
      show P.item i ≠ root j.1 by omega]
  rw [degree F.third _ ((F.items_mem _).mpr (by omega)), F.second.three]
  simp [b]

private theorem charge (P : Plan I) (r : Fin I.bins) (v : Nat) (hv : v < startA I) :
    cost (opening r) v + (∑ j : Fin 3, cost (pocket (r,j)) v) +
      (∑ j : Fin 3, cost (startFace P (r,j)) v) =
      if v/4 = r.val ∧ v%4 ≠ 2 then 4 else 0 := by
  have pos := positions (I := I)
  have nr : v ≠ root r := by have := root_bounds r; omega
  have ni (j : Fin 3) : v ≠ P.item (r,j) := by have := P.item_bounds (r,j); omega
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp [cost, opening,binFace,pocket,startFace,corner,Face.hit,nr,ni]
  by_cases h : v = 4*r.val
  · subst v; simp
  by_cases j : v = 4*r.val + 1
  · simp [j]; omega
  by_cases k : v = 4*r.val + 3
  · simp [k]; omega
  · simp [h,j,k]; omega

private theorem base_lookup (m v : Nat) (hm : 0 < m) (hv : v < 4*m+3) :
    (skeletonBase m)[v]? = some (min 3 v + min 3 (4*m+2-v)) := by
  obtain ⟨t,rfl⟩ : ∃ t, m=t+1 := ⟨m-1,by omega⟩
  by_cases h : v < 3
  · have : v=0 ∨ v=1 ∨ v=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [skeletonBase] <;> omega
  · obtain ⟨j,rfl⟩ : ∃ j, v=j+3 := ⟨v-3,by omega⟩
    change ((List.replicate (4*t+1) 6) ++ [5,4,3])[j]? = _
    rw [List.getElem?_append]
    simp only [List.length_replicate]
    split
    · rename_i hj
      simp [hj]; omega
    · rename_i hj
      have : j-(4*t+1)=0 ∨ j-(4*t+1)=1 ∨ j-(4*t+1)=2 := by omega
      rcases this with h'|h'|h' <;> rw [h'] <;> simp <;> omega

private theorem bonus_lookup (m v : Nat) (hv : v < 4*m+3) :
    (bonus m)[v]? = some (if v/4 < m ∧ v%4 ≠ 2 then 4 else 0) := by
  induction m generalizing v with
  | zero =>
    have : v=0 ∨ v=1 ∨ v=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [bonus]
  | succ m ih =>
    by_cases h : v < 4
    · have : v=0 ∨ v=1 ∨ v=2 ∨ v=3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> simp [bonus]
    · have eq := ih (v-4) (by omega)
      rw [bonus,List.getElem?_append_right (by simp; omega)]
      simp only [List.length_cons,List.length_nil]
      rw [eq]
      have ev : (v-4)%4 = v%4 := by omega
      have em : (v-4)/4<m ↔ v/4<m+1 := by omega
      simp [ev,em]

theorem starts_core (v : Nat) (h : v < startA I) :
    (core I.bins)[v]? = some (F.starts.neighbors v).length := by
  have counts : (∑ r : Fin I.bins, if v/4 = r.val ∧ v%4 ≠ 2 then 4 else 0) =
      if v/4 < I.bins ∧ v%4 ≠ 2 then 4 else 0 := by
    split
    · rename_i hh
      rw [Finset.sum_eq_single (⟨v/4,hh.1⟩ : Fin I.bins)]
      · simp [hh.2]
      · intro r _ ne; simp only [ne_eq, Fin.ext_iff] at ne; split_ifs <;> omega
      · simp
    · apply Finset.sum_eq_zero
      intro r _
      split_ifs <;> omega
  have hm := P.valid.1
  have hv : v < 4*I.bins+3 := h
  rw [degree F.third _ ((F.items_mem _).mpr (.inl h)),
      degree F.second _ ((F.roots_mem _).mpr (.inl h)),
      degree F.first _ ((sk_vertices P.valid _).mpr h)]
  rw [skeleton,cube_degree _ _ (by omega), show 4*I.bins-1+3=4*I.bins+2 by omega]
  rw [Fintype.sum_prod_type (fun i => cost (pocket i) v),
      Fintype.sum_prod_type (fun i => cost (startFace P i) v),
      Nat.add_assoc, Nat.add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [← Nat.add_assoc, charge P _ v h, counts]
  simp [core,List.getElem?_zipWith,base_lookup _ _ hm hv,bonus_lookup _ _ hv]

end Recognition.RevisionConstruction.Frame
