import RevisionEuler

/-!
The first four matchings give an injective successor map on all low
vertices except the caps. The four phases of this map exclude both
digons and triangles. No embedding rotation needs to be chosen.
-/
namespace Recognition.RevisionFlow
open Layers Reduction EliminationResult
variable {d : List Nat} (M : Model d) (L Y : Finset Nat)

def advance (i j : Nat) : Prop := (i < 3 ∧ j = i+1) ∨ (i = 3 ∧ j = 0)

structure Strips where
  step : Nat → Nat
  phase : Nat → Nat
  inside : ∀ x ∈ L \ Y, step x ∈ L
  edge : ∀ x ∈ L \ Y, M.edge x (step x)
  injective : Set.InjOn step ↑(L \ Y)
  progress : ∀ x ∈ L \ Y, advance (phase x) (phase (step x))

variable {M L Y} (P : Strips M L Y)

private theorem noreturn {x y : Nat} (hx : x ∈ L \ Y) (hy : y ∈ L \ Y)
    (xy : P.step x = y) : P.step y ≠ x := by
  have a := P.progress x hx
  have b := P.progress y hy
  rw [xy] at a
  intro h
  rw [h] at b
  unfold advance at *
  omega

/-- Count *ordered* pairs. The successor graph and its transpose
are disjoint, so equality in Euler's bound leaves no further low edge. -/
theorem rigid_edges (v : TableValid d) (sub : L ⊆ Finset.range d.length)
    (tips : Y ⊆ L) (large : L.card + 4 ≤ d.length)
    (deg : ∀ x ∈ L, d[x]?.getD 0 = if x ∈ Y then 3 else 4) :
    (∀ x ∈ L, ∀ y ∈ L, M.edge x y →
      (x ∈ L \ Y ∧ P.step x = y) ∨ (y ∈ L \ Y ∧ P.step y = x)) ∧
    (∀ x < d.length, x ∉ L → (nb M L x).card + 3 ≤ d[x]?.getD 0) := by
  classical
  let E := (L ×ˢ L).filter (fun p => M.edge p.1 p.2)
  let D := L \ Y
  let f (x : Nat) := (x, P.step x)
  let g (x : Nat) := (P.step x, x)
  have mem (x y : Nat) : (x,y) ∈ E ↔ x ∈ L ∧ y ∈ L ∧ M.edge x y := by
    simp [E,and_assoc]
  have card : E.card = ∑ x ∈ L, (nb M L x).card := by
    simp only [E,Finset.card_filter,Finset.sum_product,nb]
  have ss : D.image f ∪ D.image g ⊆ E := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (mem ..).mpr ⟨(Finset.mem_sdiff.mp hx).1,P.inside x hx,P.edge x hx⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (mem ..).mpr ⟨P.inside x hx,(Finset.mem_sdiff.mp hx).1,edge_sym M (P.edge x hx)⟩
  have dis : Disjoint (D.image f) (D.image g) := by
    rw [Finset.disjoint_left]
    rintro p hp hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hq
    exact noreturn P hx hy (congrArg Prod.snd e.symm) (congrArg Prod.fst e)
  have n : (D.image f ∪ D.image g).card = 2*(L.card-Y.card) := by
    rw [Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ (show Function.Injective f from fun _ _ e => congrArg Prod.fst e),
      Finset.card_image_of_injective _ (show Function.Injective g from fun _ _ e => congrArg Prod.snd e),
      two_mul,Finset.card_sdiff_of_subset tips]
  have le := Finset.card_le_card ss
  rw [n,card] at le
  obtain ⟨eq,high⟩ := euler v M L Y sub tips large deg le
  have exactE := Finset.eq_of_subset_of_card_le ss (by rw [n,card,eq])
  refine ⟨?_,high⟩
  intro x hx y hy e
  have h := (mem x y).mpr ⟨hx,hy,e⟩
  rw [← exactE] at h
  rcases Finset.mem_union.mp h with a|a
  · obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp a
    have : z = x := congrArg Prod.fst eq
    subst z
    exact .inl ⟨hz,congrArg Prod.snd eq⟩
  · obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp a
    have : z = y := congrArg Prod.snd eq
    subst z
    exact .inr ⟨hz,congrArg Prod.fst eq⟩

def Exact (P : Strips M L Y) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, M.edge x y →
    (x ∈ L \ Y ∧ P.step x = y) ∨ (y ∈ L \ Y ∧ P.step y = x)

variable (closed : Exact P)
include closed

private theorem parity {x y} (hx : x ∈ L) (hy : y ∈ L) (e : M.edge x y) :
    P.phase x % 2 ≠ P.phase y % 2 := by
  rcases closed x hx y hy e with ⟨h,rfl⟩|⟨h,rfl⟩
  · have := P.progress _ h
    unfold advance at this
    omega
  · have := P.progress _ h
    unfold advance at this
    omega

private theorem opposite_high {x y z} (hx : x ∈ L) (hy : y ∈ L) (f : M.triangle x y z) :
    z ∉ L := by
  intro hz
  obtain ⟨a,b,c⟩ := face_edges M f
  have := parity P closed hx hy a
  have := parity P closed hx hz b
  have := parity P closed hy hz c
  omega

private theorem two_high {x y} (hx : x ∈ L) (hy : y ∈ L) (e : M.edge x y) :
    ∃ a b : Nat, a ≠ b ∧ a ∉ L ∧ b ∉ L ∧ M.triangle x y a ∧ M.triangle x y b := by
  obtain ⟨u,v,rfl,rfl,z,F⟩ := e
  obtain ⟨w,ne,G,_⟩ := M.map.twoSides F
  have f : M.triangle (M.label u) (M.label v) (M.label z) := ⟨u,v,z,rfl,rfl,rfl,F⟩
  have g : M.triangle (M.label u) (M.label v) (M.label w) := ⟨u,v,w,rfl,rfl,rfl,G⟩
  exact ⟨_,_,fun h => ne (M.inj _ _ h.symm),opposite_high P closed hx hy f,
    opposite_high P closed hx hy g,f,g⟩

omit closed in
private theorem high_le (sub : L ⊆ Finset.range d.length)
    (deg : ∀ x ∈ L, d[x]?.getD 0 = if x ∈ Y then 3 else 4)
    {x} (hx : x ∈ L \ Y) :
    (nb M (Finset.range d.length \ L) (P.step x)).card ≤ 2 := by
  have hy := P.inside x hx
  have split := high_card M L sub (Finset.mem_range.mp (sub hy))
  rw [deg _ hy] at split
  have mx := (mem_nb M (S := L)).mpr ⟨(Finset.mem_sdiff.mp hx).1,edge_sym M (P.edge x hx)⟩
  split at split
  · have := Finset.card_pos.mpr ⟨x,mx⟩
    omega
  · rename_i notY
    have hd := Finset.mem_sdiff.mpr ⟨hy,notY⟩
    have mz := (mem_nb M (S := L)).mpr ⟨P.inside _ hd,P.edge _ hd⟩
    have : 1 < (nb M L (P.step x)).card :=
      Nat.lt_of_not_ge fun le => noreturn P hx hd rfl (Finset.card_le_one.mp le _ mz _ mx)
    omega

private theorem common (sub : L ⊆ Finset.range d.length)
    (deg : ∀ x ∈ L, d[x]?.getD 0 = if x ∈ Y then 3 else 4)
    {x y i} (hx : x ∈ L) (hy : y ∈ L) (e : M.edge x y)
    (recv : ∃ p ∈ L \ Y, P.step p = y) (hi : i ∉ L) (iy : M.edge y i) :
    M.triangle x y i := by
  obtain ⟨p,hp,hpy⟩ := recv
  have le := high_le P sub deg hp
  rw [hpy] at le
  obtain ⟨a,b,ne,ha,hb,fa,fb⟩ := two_high P closed hx hy e
  let S := Finset.range d.length \ L
  have mem {v} (hv : v ∉ L) (ev : M.edge y v) : v ∈ nb M S y :=
    (mem_nb M).mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (edge_lt M ev).2,hv⟩,ev⟩
  have eq : {a,b} = nb M S y := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_pair ne]; exact le)
    exact Finset.insert_subset (mem ha (face_edges M fa).2.2) (Finset.singleton_subset_iff.mpr
      (mem hb (face_edges M fb).2.2))
  have h := mem hi iy
  rw [← eq,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl
  · exact fa
  · exact fb

omit closed in
private theorem rot {x y z} (f : M.triangle x y z) : M.triangle y z x := by
  obtain ⟨a,b,c,rfl,rfl,rfl,F⟩ := f
  exact ⟨b,c,a,rfl,rfl,rfl,M.map.rot F⟩

omit closed in
private theorem two_sides {x y a b c} (ha : M.triangle x y a) (hb : M.triangle x y b)
    (ne : a ≠ b) (hc : M.triangle x y c) : c = a ∨ c = b := by
  obtain ⟨u,v,f,rfl,rfl,rfl,F⟩ := ha
  obtain ⟨u',v',g,hu,hv,rfl,G⟩ := hb
  obtain ⟨u'',v'',w,hu',hv',rfl,W⟩ := hc
  have := M.inj u' u hu
  have := M.inj v' v hv
  have := M.inj u'' u hu'
  have := M.inj v'' v hv'
  subst_vars
  obtain ⟨z,_,_,two⟩ := M.map.twoSides F
  rcases two _ G with rfl|rfl
  · exact False.elim (ne rfl)
  rcases two _ W with rfl|rfl <;> simp

/- A class of vertices with at least two representatives in every
incident face is isolated in the dual. -/
omit closed in
private theorem dual (M : Model d) (B : Finset Nat)
    (sealed : ∀ x ∈ B, ∀ y z, M.triangle x y z → y ∈ B ∨ z ∈ B)
    (x : Nat) (hx : x ∈ B) (lt : x < d.length) (y : Nat) (hy : y < d.length) :
    y ∈ B ∨ ∃ z ∈ B, M.edge y z := by
  obtain ⟨u,rfl⟩ := (M.hits _).mp lt
  obtain ⟨v,rfl⟩ := (M.hits _).mp hy
  obtain ⟨a,b,ab⟩ := M.map.incident u
  obtain ⟨c,e,ce⟩ := M.map.incident v
  let touched (t : Rigidity.Triangle M.V) :=
    M.label t.a ∈ B ∨ M.label t.b ∈ B ∨ M.label t.c ∈ B
  have go (t : Rigidity.Triangle M.V)
      (w : Rigidity.Walk M.map.face ⟨u,a,b⟩ t) :
      M.map.face t.a t.b t.c ∧ touched t := by
    induction w with
    | nil => exact ⟨ab,.inl hx⟩
    | rot _ ih =>
      refine ⟨M.map.rot ih.1,?_⟩
      rcases ih.2 with h|h|h
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)
    | flip _ ih =>
      refine ⟨M.map.flip ih.1,?_⟩
      rcases ih.2 with h|h|h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    | @cross i j k l _ F ih =>
      refine ⟨F,?_⟩
      rcases ih.2 with h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · have alt := sealed _ h (M.label i) (M.label j)
          ⟨k,i,j,rfl,rfl,rfl,M.map.rot (M.map.rot ih.1)⟩
        exact alt.elim Or.inl (fun g => .inr (.inl g))
  have endpt := (go _ (M.map.connected ab ce)).2
  rcases endpt with h|h|h
  · exact .inl h
  · exact .inr ⟨_,h,v,c,rfl,rfl,e,ce⟩
  · exact .inr ⟨_,h,v,e,rfl,rfl,c,M.map.flip (M.map.rot (M.map.rot ce))⟩

/-- Any predicate on the low labels holding at every cap and inherited
from a successor holds everywhere. In particular, a separate cycle of
X-vertices is impossible. -/
theorem propagation (sub : L ⊆ Finset.range d.length)
    (deg : ∀ x ∈ L, d[x]?.getD 0 = if x ∈ Y then 3 else 4)
    (nonempty : Y.Nonempty) (tips : Y ⊆ L)
    (Good : Nat → Prop) (cap : ∀ y ∈ Y, Good y)
    (back : ∀ x ∈ L \ Y, Good (P.step x) → Good x) :
    ∀ x ∈ L, Good x := by
  classical
  let B := L.filter fun x => ¬Good x
  have domain (x) (hx : x ∈ B) : x ∈ L \ Y := by
    obtain ⟨xl,no⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_sdiff.mpr ⟨xl,fun h => no (cap x h)⟩
  have stay (x) (hx : x ∈ B) : P.step x ∈ B :=
    Finset.mem_filter.mpr ⟨P.inside x (domain _ hx),
      fun h => (Finset.mem_filter.mp hx).2 (back x (domain _ hx) h)⟩
  have perm : B.image P.step = B := by
    have inj : Set.InjOn P.step ↑B := fun a ha b hb => P.injective (domain a ha) (domain b hb)
    apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_iff.mpr inj).ge
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact stay _ hp
  have prior (x) (hx : x ∈ B) : ∃ p ∈ B, P.step p = x :=
    Finset.mem_image.mp (show x ∈ B.image P.step by rw [perm]; exact hx)
  have adjacent (x) (hx : x ∈ B) (y) (hy : y ∈ L) (e : M.edge x y) : y ∈ B := by
    rcases closed _ (Finset.mem_filter.mp hx).1 _ hy e with ⟨_,rfl⟩|⟨dy,ey⟩
    · exact stay _ hx
    obtain ⟨p,hp,ep⟩ := prior x hx
    have eq := P.injective dy (domain p hp) (ey.trans ep.symm)
    exact eq.symm ▸ hp
  have closure (x) (hx : x ∈ B) (y z) (F : M.triangle x y z) : y ∈ B ∨ z ∈ B := by
    obtain ⟨xy,_,_⟩ := face_edges M F
    by_cases hy : y ∈ L
    · exact .inl (adjacent x hx y hy xy)
    obtain ⟨p,hp,ep⟩ := prior x hx
    have dx := domain x hx
    have dp := domain p hp
    have xl := (Finset.mem_sdiff.mp dx).1
    have recv : ∃ t ∈ L \ Y, P.step t = x := ⟨p,dp,ep⟩
    have px := P.edge p dp
    rw [ep] at px
    have f := common P closed sub deg (Finset.mem_sdiff.mp dp).1 xl px recv hy xy
    have g := common P closed sub deg (P.inside _ dx) xl (edge_sym M (P.edge _ dx)) recv hy xy
    rcases two_sides (rot f) (rot g) (Ne.symm (noreturn P dp dx ep)) F with rfl|rfl
    · exact .inr hp
    · exact .inr (stay _ hx)
  intro x hx
  by_contra no
  have bx : x ∈ B := Finset.mem_filter.mpr ⟨hx,no⟩
  obtain ⟨y,hy⟩ := nonempty
  have out : y ∉ B := fun h => (Finset.mem_sdiff.mp (domain _ h)).2 hy
  rcases dual M B closure _ bx (Finset.mem_range.mp (sub hx)) y (Finset.mem_range.mp (sub (tips hy)))
      with bad | ⟨z,hz,e⟩
  · exact out bad
  · exact out (adjacent z hz _ (tips hy) (edge_sym M e))

theorem endpoints {ι : Type} (sub : L ⊆ Finset.range d.length)
    (deg : ∀ x ∈ L, d[x]?.getD 0 = if x ∈ Y then 3 else 4)
    (nonempty : Y.Nonempty) (tips : Y ⊆ L) (item bin : ι → Nat)
    (hi : ∀ i, item i ∉ L) (hr : ∀ i, bin i ∉ L)
    (cap : ∀ y ∈ Y, ∃ i, M.edge y (item i) ∧ M.edge y (bin i)) :
    ∀ x ∈ L, ∃ i, M.edge x (item i) ∧ M.edge x (bin i) := by
  apply propagation P closed sub deg nonempty tips _ cap
  rintro x hx ⟨i,a,b⟩
  have lift {v : Nat} (hv : v ∉ L) (e : M.edge (P.step x) v) := common P closed sub deg (Finset.mem_sdiff.mp hx).1
    (P.inside x hx) (P.edge x hx) ⟨x,hx,rfl⟩ hv e
  exact ⟨i,(face_edges M (lift (hi i) a)).2.1,(face_edges M (lift (hr i) b)).2.1⟩

end Recognition.RevisionFlow
