import RevisionMatching
import Mathlib.Data.Finset.Card

/-! §3.1, reading the paths in a map. Instead of constructing an ordered
list for each path, propagate its pair of high neighbours backwards.
The set where propagation fails would be a union of cycles, and every
face meeting it would contain at least two of its vertices. -/
namespace Recognition.RevisionFlow
open Layers Reduction
variable {d : List Nat} (M : Model d)

noncomputable def nb (S : Finset Nat) (x : Nat) : Finset Nat := by
  classical exact S.filter (M.edge x)

@[simp] theorem mem_nb {S : Finset Nat} {x y} :
    y ∈ nb M S x ↔ y ∈ S ∧ M.edge x y := by classical simp [nb]

theorem edge_lt {x y} (h : M.edge x y) : x < d.length ∧ y < d.length := by
  obtain ⟨a,b,rfl,rfl,_⟩ := h
  exact ⟨bound M a,bound M b⟩

theorem edge_sym {x y} (h : M.edge x y) : M.edge y x := by
  obtain ⟨a,b,rfl,rfl,c,f⟩ := h
  exact ⟨b,a,rfl,rfl,c,M.map.flip f⟩

theorem edge_ne {x y} (h : M.edge x y) : x ≠ y := by
  obtain ⟨a,b,rfl,rfl,c,f⟩ := h
  exact fun eq => M.map.distinct f (M.inj _ _ eq)

theorem nb_card (x : Nat) (hx : x < d.length) :
    (nb M (Finset.range d.length) x).card = d[x]?.getD 0 := by
  classical
  let i : Fin d.length := ⟨x,hx⟩
  let G := Transfer.graph M
  have e : nb M (Finset.range d.length) x =
      ((List.range d.length).filter (SourceConverse.natAdj G x)).toFinset := by
    ext y
    simp only [mem_nb,Finset.mem_range,List.mem_toFinset,List.mem_filter,List.mem_range]
    refine and_congr_right fun hy => ?_
    let j : Fin d.length := ⟨y,hy⟩
    exact (Transfer.same_edges M i j).trans (by rw [← SourceConverse.natAdj_fin G i j])
  rw [e,List.toFinset_card_of_nodup (List.nodup_range.filter _),SourceConverse.degree_count G i,
    Transfer.graph_realizes M i,List.getElem?_eq_getElem hx]
  rfl

theorem high_card (L : Finset Nat) (sub : L ⊆ Finset.range d.length) {x} (hx : x < d.length) :
    (nb M (Finset.range d.length \ L) x).card + (nb M L x).card = d[x]?.getD 0 := by
  classical
  rw [← nb_card M x hx,← Finset.card_union_of_disjoint]
  · congr 1
    ext y
    simp only [Finset.mem_union,mem_nb,Finset.mem_sdiff]
    grind
  · exact Finset.disjoint_left.mpr fun y hy h => (Finset.mem_sdiff.mp ((mem_nb M).mp hy).1).2
      ((mem_nb M).mp h).1

end Recognition.RevisionFlow
