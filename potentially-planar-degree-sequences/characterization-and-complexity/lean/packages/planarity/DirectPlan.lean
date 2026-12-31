import DirectCut
import DirectTree
import DirectPost

/-! The order is computed directly from the auxiliary graph and the
incidence pieces. The separator theorem is needed only to show that
generation succeeds. The width of a returned order is unconditional
for any model satisfying the connectedness, contact and load bounds. -/
namespace Recognition.DirectPlan
open Finset StateIso MinorWidth PlanarDegrees.Frontier

def edge (H : Colored m) (x y : Nat) : Bool :=
  if hx : x < m then
    if hy : y < m then H.edge ⟨x,hx⟩ ⟨y,hy⟩ else false
  else false

theorem edge_iff (H : Colored m) (x y : Nat) :
    edge H x y = true ↔ adjacency H x y := by
  constructor
  · unfold edge
    split
    · rename_i hx
      split
      · rename_i hy
        intro h
        exact ⟨⟨x,hx⟩,⟨y,hy⟩,rfl,rfl,h⟩
      · simp
    · simp
  · rintro ⟨i,j,rfl,rfl,h⟩
    simpa [edge] using h

theorem sound (H : Colored m) : DirectTree.Sound (edge H) (DirectCut.find (edge H)) :=
  fun _ eq => DirectCut.find_spec eq

theorem complete (H : Colored m)
    (sep : Outline.Separators (List.range m) (adjacency H) (fun _ => 1)) :
    DirectTree.Complete (List.range m) (DirectCut.find (edge H)) := by
  have rel : (fun x y => edge H x y = true) = adjacency H := by
    funext x y; exact propext (edge_iff H x y)
  rw [← rel] at sep
  intro xs sub nd ne
  exact DirectCut.find_some sep sub nd ne

/-- Convert the actual home addresses output by recursion to a hierarchy
on finite labels. The spine estimate uses the same geometric sum as the
face-ordering argument. -/
theorem addresses {H : Colored m} {h : DirectTree.Home}
    (ok : DirectTree.build (DirectCut.find (edge H)) (List.range m) = some h) :
    ∃ D : Hierarchy H (28*(m.sqrt+1)), D.home = fun i => h i.val := by
  obtain ⟨D,rfl⟩ := DirectTree.build_spec (sound H) List.nodup_range ok
  let home (i : Fin m) := D.home i.val
  refine ⟨⟨home,?_,?_⟩,rfl⟩
  · intro i j e
    exact (D.nested i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt)
      ((edge_iff H _ _).mpr ⟨i,j,rfl,rfl,e⟩)).imp (ancestor_prefix ..).mp (ancestor_prefix ..).mp
  · intro p
    obtain ⟨xs,cs,_,nd,mass,chain,includes⟩ := D.path p
    have incl : (spine home p).image Fin.val ⊆ xs.toFinset := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact List.mem_toFinset.mpr
        (includes _ (List.mem_range.mpr x.isLt) ((ancestor_prefix ..).mpr (mem_filter.mp hx).2))
    have card := Finset.card_le_card incl
    rw [card_image_of_injective _ Fin.val_injective,List.toFinset_card_of_nodup nd] at card
    have bound := separator_chain_bound chain
    simp [Outline.weight,Outline.mass] at bound mass
    have sq := Nat.lt_succ_sqrt m
    nlinarith

def plan (H : Colored m) (pieces : Fin n → Finset (Fin m)) : Option (Equiv.Perm (Fin n)) :=
  (DirectTree.build (DirectCut.find (edge H)) (List.range m)).map fun home =>
    DirectPost.perm pieces (fun i => home i.val)

theorem plan_sound {A : Colored n} {H : Colored m} (M : Model A H c)
    {p : Equiv.Perm (Fin n)} (h : plan H M.pieces = some p) :
    LayoutSearch.Narrow A (c*(28*(m.sqrt+1))) p := by
  obtain ⟨home,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨D,hd⟩ := addresses ok
  rw [← hd]
  exact DirectPost.perm_narrow M D

theorem plan_spec {A : Colored n} {H : Colored m} (M : Model A H c)
    (sep : Outline.Separators (List.range m) (adjacency H) (fun _ => 1)) :
    ∃ p, plan H M.pieces = some p ∧ LayoutSearch.Narrow A (c*(28*(m.sqrt+1))) p := by
  obtain ⟨h,ok⟩ := DirectTree.build_some (sound H) (complete H sep) List.nodup_range
  have result : plan H M.pieces = some (DirectPost.perm M.pieces (fun i => h i.val)) :=
    by rw [plan,ok]; rfl
  exact ⟨_,result,plan_sound M result⟩

end Recognition.DirectPlan
