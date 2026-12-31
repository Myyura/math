import LayoutSearch

/-! An executable postorder of the incidence graph from its connected pieces
in the auxiliary graph. The inputs to `order` are the pieces and the separator
addresses. Neither an embedding of the candidate nor a search over orders
is required. -/
namespace Recognition.DirectPost
open Finset StateIso MinorWidth LayoutSearch

private def sites (s : Finset (Fin m)) :=
  (List.finRange m).filter fun x => decide (x ∈ s)

private theorem mem_sites {s : Finset (Fin m)} {x : Fin m} :
    x ∈ sites s ↔ x ∈ s := by
  simp [sites]

/-- The address of the shallowest separator meeting a piece. The empty
case permits a total function, and is excluded by `Model.nonempty`. -/
def top (s : Finset (Fin m)) (home : Fin m → List Nat) :=
  if h : sites s ≠ [] then home ((sites s).minOn (fun x => (home x).length) h)
  else []

private theorem top_spec (s : Finset (Fin m)) (home : Fin m → List Nat) (hs : s.Nonempty) :
    ∃ x ∈ s, top s home = home x ∧ ∀ y ∈ s, (home x).length ≤ (home y).length := by
  obtain ⟨x,hx⟩ := hs
  have ne : sites s ≠ [] := List.ne_nil_of_mem (mem_sites.mpr hx)
  unfold top
  rw [dite_eq_left ne]
  refine ⟨_, mem_sites.mp List.minOn_mem, rfl, ?_⟩
  intro y hy
  exact List.apply_minOn_le_of_mem (f := fun z => (home z).length) (mem_sites.mpr hy)

/-- Reverse lexicographic order of addresses visits each subtree consecutively,
with descendants before ancestors. Ties are resolved by the vertex index. -/
def perm (pieces : Fin n → Finset (Fin m)) (home : Fin m → List Nat) :=
  Tuple.sort (fun i => OrderDual.toDual (top (pieces i) home))

def order (pieces : Fin n → Finset (Fin m)) (home : Fin m → List Nat) :=
  List.ofFn (perm pieces home)

variable {A : Colored n} {H : Colored m} {c w : Nat}

/-- A connected piece lies below its computed top. Touching pieces have
comparable tops and the load bounds how many pieces can charge one site. -/
theorem hierarchy_spec (M : Model A H c) (D : Hierarchy H w) :
    ∃ F : Hierarchy A (c*w), F.home = fun v => top (M.pieces v) D.home := by
  have picked (v) := top_spec (M.pieces v) D.home (M.nonempty v)
  let root (v) := (picked v).choose
  have inside (v) : root v ∈ M.pieces v := (picked v).choose_spec.1
  have minLength (v) (x) (hx : x ∈ M.pieces v) : (D.home (root v)).length ≤ (D.home x).length :=
    (picked v).choose_spec.2.2 x hx
  have ancestor (v) (x) (mem : x ∈ M.pieces v) : D.home (root v) <+: D.home x := by
    have walk := M.connected v _ (inside v) x mem
    induction walk with
    | refl => exact List.prefix_rfl
    | @step y z _ next ih =>
      obtain ⟨hy,hz,step⟩ := next
      specialize ih hy
      have cmp : D.home y <+: D.home z ∨ D.home z <+: D.home y :=
        step.elim (D.adjacent _ _) (fun h => (D.adjacent _ _ h).symm)
      exact cmp.elim ih.trans (fun h => List.prefix_of_prefix_length_le ih h (minLength v z hz))
  let home (v) := D.home (root v)
  refine ⟨⟨home,?_,?_⟩,funext (fun v => (picked v).choose_spec.2.1.symm)⟩
  · intro i j e
    obtain ⟨x,hx,y,hy,contact⟩ := M.meets i j e
    have a := ancestor i x hx
    have b := ancestor j y hy
    rcases contact with rfl|edge|edge
    · exact List.prefix_or_prefix_of_prefix a b
    · rcases D.adjacent _ _ edge with xy|yx
      · exact List.prefix_or_prefix_of_prefix (a.trans xy) b
      · exact List.prefix_or_prefix_of_prefix a (b.trans yx)
    · rcases D.adjacent _ _ edge with yx|xy
      · exact List.prefix_or_prefix_of_prefix a (b.trans yx)
      · exact List.prefix_or_prefix_of_prefix (a.trans xy) b
  · intro p
    apply (Finset.card_le_mul_card_image_of_maps_to (f := root) (t := spine D.home p)
      (fun _ mem => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2⟩) c ?_).trans
      (Nat.mul_le_mul_left _ (D.cap p))
    intro x _
    apply (card_le_card ?_).trans (M.load x)
    intro i mem
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2 ▸ inside i⟩

/-- Every external neighbour of a nonempty prefix belongs to the spine of
the last processed vertex, including prefixes ending partway through a tie. -/
theorem narrow_postorder (D : Hierarchy A w) (p : Equiv.Perm (Fin n))
    (ordered : ∀ {i j : Fin n}, i ≤ j → D.home (p j) ≤ D.home (p i)) :
    Narrow A w p := by
  intro j
  apply (card_le_card (t := spine D.home (D.home (p j))) ?_).trans (D.cap _)
  intro y hy
  obtain ⟨_,out,x,hx,adj⟩ := mem_filter.mp hy
  have a : p.symm x ≤ j := (mem_filter.mp hx).2
  have b : j < p.symm y := lt_of_not_ge (fun bad => out (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have byj : D.home y ≤ D.home (p j) := by simpa using ordered b.le
  have jbx : D.home (p j) ≤ D.home x := by simpa using ordered a
  have cmp : D.home y <+: D.home x ∨ D.home x <+: D.home y := by
    rcases adj with h|h
    · exact (D.adjacent x y h).symm
    · exact D.adjacent y x h
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  apply (ancestor_prefix ..).mp
  rcases cmp with h|h
  · exact Outline.convex ((ancestor_prefix ..).mpr List.prefix_rfl) ((ancestor_prefix ..).mpr h)
      (List.not_lt.mp (not_lt.mpr byj)) (List.not_lt.mp (not_lt.mpr jbx))
  · have e := le_antisymm (byj.trans jbx)
      (le_of_not_gt (List.not_lt.mpr (Outline.isAncestor_le ((ancestor_prefix ..).mpr h))))
    have z := le_antisymm byj (e ▸ jbx)
    rw [z]
    exact (ancestor_prefix ..).mpr List.prefix_rfl

theorem perm_narrow (M : Model A H c) (D : Hierarchy H w) :
    Narrow A (c*w) (perm M.pieces D.home) := by
  obtain ⟨F,home⟩ := hierarchy_spec M D
  apply narrow_postorder F
  intro i j le
  rw [home]
  exact Tuple.monotone_sort (fun v => OrderDual.toDual (top (M.pieces v) D.home)) le

theorem order_spec (M : Model A H c) (D : Hierarchy H w) :
    ∃ p : Equiv.Perm (Fin n), order M.pieces D.home = List.ofFn p ∧ Narrow A (c*w) p :=
  ⟨_, rfl, perm_narrow M D⟩

theorem order_sound (M : Model A H c) (D : Hierarchy H w) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, index (order M.pieces D.home) i = p i) ∧ Narrow A (c*w) p := by
  refine ⟨_, ?_, perm_narrow M D⟩
  intro i
  simp [index,order]

end Recognition.DirectPost
