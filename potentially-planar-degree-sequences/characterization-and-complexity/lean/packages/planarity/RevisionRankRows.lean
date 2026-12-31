import RevisionRankPacking
import Mathlib.Data.Multiset.Sort

/-! The two independently varying halves of the sorted output in Corollary 3.4. -/
namespace Recognition.RevisionRank
open Reduction SparseBoundary

def itemCode (w : ℕ) := 2^19 * (5 + 4*w) - 64

/-- Only the following specialization of the reduction is needed. The two
fixed lists may depend on k, but must work for *all* valid weight lists. -/
def ReductionFamily : Prop := ∀ k : ℕ, 0 < k →
    ∃ roots bg : List ℕ, roots.length = k ∧
      (∀ x∈roots, itemCode (20*k) ≤ x) ∧
      (∀ x∈bg, x ≤ 2^19*10) ∧
      bg.length + 4*k ≤ 3^19*(4*k*(52*k)+14*k+3) ∧
      ∀ w : List ℕ, Valid ⟨w,k,52*k⟩ →
        let d := roots ++ bg ++ w.map itemCode
        TableValid d ∧ Graphic d ∧ (Planaric d ↔ ThreePartition ⟨w,k,52*k⟩)

noncomputable def ordered (xs : List ℕ) := (xs : Multiset ℕ).sort (·≥·)

theorem order_perm (xs : List ℕ) : (ordered xs).Perm xs :=
  Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)

theorem order_desc (xs : List ℕ) : (ordered xs).Pairwise (·≥·) := Multiset.pairwise_sort _ _

noncomputable def left (k : ℕ) (roots : List ℕ) (t : Finset ℕ) :=
  ordered (roots ++ List.replicate k (itemCode (20*k)) ++ (t.toList.map (middle k)).map itemCode)

noncomputable def right (k : ℕ) (bg : List ℕ) (s : Finset ℕ) :=
  ordered ((s.toList.map (small k)).map itemCode ++ bg)

variable {k a : ℕ} {roots bg : List ℕ} {s t : Finset ℕ}

theorem block_perm :
    (left k roots t ++ right k bg s).Perm (roots ++ bg ++ (items k s t).map itemCode) := by
  unfold left right
  apply ((order_perm _).append (order_perm _)).trans
  rw [← Multiset.coe_eq_coe]
  simp only [items,List.map_append,List.map_replicate,← Multiset.coe_add]
  ac_rfl

theorem block_lengths (hr : roots.length = k) (hs : s ∈ subsetClass k a) (ht : t ∈ subsetClass k a) :
    (left k roots t).length = 3*k ∧ (right k bg s).length = bg.length + k := by
  unfold left right
  simp only [(order_perm _).length_eq,List.length_append,List.length_replicate,List.length_map,
    lists_len hs,lists_len ht,hr]
  omega

/-- The fixed threshold corresponding to weight 16k separates the two
blocks for every pair of indices, including distinct indices. -/
theorem block_order (hk : 0 < k) (hr : ∀ x∈roots, itemCode (20*k) ≤ x)
    (hb : ∀ x∈bg, x ≤ 2^19*10) (hs : s ∈ subsetClass k a) (ht : t ∈ subsetClass k a) :
    (left k roots t ++ right k bg s).Pairwise (·≥·) := by
  unfold left right
  refine List.pairwise_append.mpr ⟨order_desc _,order_desc _,?_⟩
  intro x hx y hy
  replace hx := (order_perm _).mem_iff.mp hx
  replace hy := (order_perm _).mem_iff.mp hy
  apply le_trans (b := itemCode (16*k))
  · simp only [List.mem_append,List.mem_map] at hy
    rcases hy with ⟨_,⟨i,hi,rfl⟩,rfl⟩ | h
    · have := index_lt hs hi; unfold itemCode small; omega
    · have := hb y h; unfold itemCode; omega
  · simp only [List.mem_append,List.mem_map,List.mem_replicate] at hx
    rcases hx with (h|⟨_,rfl⟩)|⟨_,⟨i,hi,rfl⟩,rfl⟩
    · have := hr x h; unfold itemCode at this ⊢; omega
    · unfold itemCode; omega
    · have := index_lt ht hi; unfold itemCode middle; omega

theorem valid_perm {xs ys : List ℕ} (p : xs.Perm ys) (hy : TableValid ys) : TableValid xs := by
  unfold TableValid
  rw [p.sum_eq,p.length_eq]
  exact ⟨hy.1,hy.2.1,fun d hd => hy.2.2 d (p.mem_iff.mp hd)⟩

def Good (d : List ℕ) := d.Pairwise (·≥·) ∧ TableValid d ∧ Graphic d

/-- A rectangle of sorted, valid, graphic lists on which planarity tests
equality of the indexing subsets. -/
theorem rectangle (red : ReductionFamily) (hk : 0 < k) (a : ℕ) :
    ∃ roots bg : List ℕ, roots.length = k ∧
      bg.length + 4*k ≤ 3^19*(4*k*(52*k)+14*k+3) ∧
      ∀ s t : ↥(subsetClass k a),
        let d := left k roots t.val ++ right k bg s.val
        Good d ∧ (Planaric d ↔ t=s) := by
  obtain ⟨roots,bg,hl,hr,hb,hsize,h⟩ := red k hk
  refine ⟨roots,bg,hl,hsize,?_⟩
  intro s t
  obtain ⟨valid,graphic,test⟩ := h _ (items_valid hk s.property t.property)
  have p := block_perm (k:=k) (s:=s.val) (t:=t.val) (roots:=roots) (bg:=bg)
  refine ⟨⟨block_order hk hr hb s.property t.property,valid_perm p valid,
    (graphic_perm p).mpr graphic⟩,?_⟩
  exact (planaric_perm p).trans (test.trans ((source_iff hk s.property t.property).trans
    (eq_comm.trans Subtype.val_inj)))

end Recognition.RevisionRank
