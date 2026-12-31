import SparseBoundary.GraphUnion

/-! Vertex sums and bridges for the forbidden-minor implementation of
planarity.  The apex may belong to at most one bag of a forbidden minor.
Deleting the label of that bag leaves a connected template.  The other
bags therefore lie on one side, and projection to that side preserves
the whole minor. -/

namespace HalfBound
open SparseBoundary Graph

namespace Glue
variable {n m k : Nat}

private def rel (G : Graph (n+1)) (H : Graph (m+1)) :
    Fin (n+m+1) → Fin (n+m+1) → Bool :=
  Fin.cases
    (Fin.cases false (Fin.addCases (fun x => G.adj 0 x.succ) (fun x => H.adj 0 x.succ)))
    (Fin.addCases
      (fun i => Fin.cases (G.adj i.succ 0)
        (Fin.addCases (fun x => G.adj i.succ x.succ) (fun _ => false)))
      (fun j => Fin.cases (H.adj j.succ 0)
        (Fin.addCases (fun _ => false) (fun x => H.adj j.succ x.succ))))

def join (G : Graph (n+1)) (H : Graph (m+1)) : Graph (n+m+1) := ofRelation (rel G H)

private theorem parts (x : Fin (n+m+1)) :
    x = 0 ∨ (∃ u : Fin n, x = (u.castAdd m).succ) ∨
    (∃ v : Fin m, x = (v.natAdd n).succ) := by
  refine Fin.cases (.inl rfl) ?_ x
  intro z
  refine Fin.addCases (fun u => ?_) (fun v => ?_) z
  · exact .inr (.inl ⟨u, rfl⟩)
  · exact .inr (.inr ⟨v, rfl⟩)

private theorem adj (G : Graph (n+1)) (H : Graph (m+1)) (x y : Fin (n+m+1)) :
    (join G H).adj x y = rel G H x y := by
  apply adj_ofRelation
  · intro i j
    rcases parts i with rfl|⟨u,rfl⟩|⟨u,rfl⟩ <;>
      rcases parts j with rfl|⟨v,rfl⟩|⟨v,rfl⟩ <;>
      simp [rel,G.adj_comm,H.adj_comm]
  · intro i
    rcases parts i with rfl|⟨u,rfl⟩|⟨u,rfl⟩ <;> simp [rel]

private def robust (R : Fin k → Fin k → Bool) :=
  ∀ p, ∃ i, i ≠ p ∧ ∀ j, j ≠ p → j = i ∨ R i j = true ∨
    ∃ t, t ≠ p ∧ R i t = true ∧ R t j = true

private theorem color {N : Nat} {F : Graph N} {R : Fin k → Fin k → Bool}
    {s} (model : F.minorTest R s = true) (source : Fin k) (paths : robust R)
    (a : Fin N) (P : Fin N → Prop)
    (invariant : ∀ x y, x ≠ a → y ≠ a → F.adj x y = true → (P x ↔ P y)) :
    ∃ p, (∀ i, i ≠ p → ∀ x ∈ s i, x ≠ a ∧ P x) ∨
         (∀ i, i ≠ p → ∀ x ∈ s i, x ≠ a ∧ ¬ P x) := by
  classical
  obtain ⟨hc,hd,hl⟩ := bag_data model
  have one : ∃ p, ∀ i, i ≠ p → ∀ x ∈ s i, x ≠ a := by
    by_cases ha : ∃ p, a ∈ s p
    · obtain ⟨p,hp⟩ := ha
      exact ⟨p,fun i hi x hx h => hd i p hi a (h ▸ hx) hp⟩
    exact ⟨source,fun i _ x hx h => ha ⟨i,h ▸ hx⟩⟩
  obtain ⟨p,hp⟩ := one
  obtain ⟨start,hs,reach⟩ := paths p
  have nonempty (i) : ∃ z,z∈s i := by
    cases he : s i with
    | nil => have hh := hc i; simp [he,connected] at hh
    | cons u us => exact ⟨u,by simp⟩
  let rep i := Classical.choose (nonempty i)
  have mem i := Classical.choose_spec (nonempty i)
  have within (i) (hi : i ≠ p) (x) (hx : x∈s i) : P x ↔ P (rep i) :=
    uniform_bag (hc i) P
      (fun x hx y hy => invariant x y (hp i hi x hx) (hp i hi y hy)) x hx _ (mem i)
  have along (i j) (hi : i ≠ p) (hj : j ≠ p) (e : R i j = true) :
      P (rep i) ↔ P (rep j) := by
    obtain ⟨x,hx,y,hy,xy⟩ := hl i j e
    exact (within i hi x hx).symm.trans
      ((invariant x y (hp i hi x hx) (hp j hj y hy) xy).trans (within j hj y hy))
  have all (i) (hi : i ≠ p) (x) (hx : x ∈ s i) : P (rep start) ↔ P x := by
    apply Iff.trans _ (within i hi x hx).symm
    rcases reach i hi with rfl|e|⟨j,hj,e,f⟩
    · rfl
    · exact along start i hs hi e
    · exact (along start j hs hj e).trans (along j i hj hi f)
  refine ⟨p, ?_⟩
  by_cases left : P (rep start)
  · exact Or.inl fun i hi x h => ⟨hp i hi x h,(all i hi x h).mp left⟩
  · exact Or.inr fun i hi x h => ⟨hp i hi x h,fun hx => left ((all i hi x h).mpr hx)⟩

private theorem project {N t : Nat} {F : Graph N} {G : Graph t}
    {R : Fin k → Fin k → Bool} {s} (model : F.minorTest R s=true)
    (ir : ∀ i, R i i=false) (p : Fin k)
    (f : Fin N → Fin t) (hom : ∀ x y, F.adj x y=true → f x=f y ∨ G.adj (f x) (f y)=true)
    (single : ∀ i, i ≠ p → ∀ x ∈ s i, ∀ y, f x = f y → x = y) :
    ∃ bags, G.minorTest R bags=true := by
  apply transfer_minor ir s model f hom
  intro i j ij x hx y hy same
  by_cases h : i = p
  · have eq := single j (by subst p; exact Ne.symm ij) y hy x same.symm
    exact (bag_data model).2.1 i j ij x hx (eq ▸ hy)
  · have eq := single i h x hx y same
    exact (bag_data model).2.1 i j ij y (eq ▸ hx) hy

theorem planar {G : Graph (n+1)} {H : Graph (m+1)} (pg : G.Planar) (ph : H.Planar) :
    (join G H).Planar := by
  let P := fun x : Fin (n+m+1) => x.val ≤ n
  have inv (x y : Fin (n+m+1)) (nx : x ≠ 0) (ny : y ≠ 0)
      (xy : (join G H).adj x y=true) : P x ↔ P y := by
    rcases parts x with rfl|⟨u,rfl⟩|⟨u,rfl⟩ <;>
      rcases parts y with rfl|⟨v,rfl⟩|⟨v,rfl⟩ <;>
      simp [P,adj,rel] at * <;> omega
  have pull {k : Nat} {R : Fin k → Fin k → Bool} (ir : ∀ i, R i i=false) (source : Fin k)
      (paths : robust R) (s) (h : (join G H).minorTest R s=true) :
      (∃ bags,G.minorTest R bags=true) ∨ (∃ bags,H.minorTest R bags=true) := by
    obtain ⟨p,l|r⟩ := color h source paths 0 P inv
    · left
      let f : Fin (n+m+1) → Fin (n+1) := Fin.cases 0 (Fin.addCases Fin.succ (fun _ => 0))
      apply project h ir p f
      · intro x y
        rcases parts x with rfl|⟨u,rfl⟩|⟨u,rfl⟩ <;>
          rcases parts y with rfl|⟨v,rfl⟩|⟨v,rfl⟩ <;>
          simp [f,adj,rel] <;> exact Or.inr
      · intro i hi x hx y eq
        obtain ⟨nx,px⟩ := l i hi x hx
        rcases parts x with rfl|⟨u,rfl⟩|⟨u,rfl⟩ <;>
          rcases parts y with rfl|⟨v,rfl⟩|⟨v,rfl⟩ <;>
          simp [f,P,Fin.ext_iff] at nx px eq ⊢ <;> omega
    · right
      let f : Fin (n+m+1) → Fin (m+1) := Fin.cases 0 (Fin.addCases (fun _ => 0) Fin.succ)
      apply project h ir p f
      · intro x y
        rcases parts x with rfl|⟨u,rfl⟩|⟨u,rfl⟩ <;>
          rcases parts y with rfl|⟨v,rfl⟩|⟨v,rfl⟩ <;>
          simp [f,adj,rel] <;> exact Or.inr
      · intro i hi x hx y eq
        obtain ⟨nx,px⟩ := r i hi x hx
        rcases parts x with rfl|⟨u,rfl⟩|⟨u,rfl⟩ <;>
          rcases parts y with rfl|⟨v,rfl⟩|⟨v,rfl⟩ <;>
          simp [f,P,Fin.ext_iff] at nx px eq ⊢ <;> omega
  exact ⟨fun ⟨s,h⟩ => (pull (by decide) 0 (by unfold robust; decide) s h).elim pg.1 ph.1,
    fun ⟨s,h⟩ => (pull (by decide) 0 (by unfold robust; decide) s h).elim pg.2 ph.2⟩

theorem degree_apex (G : Graph (n+1)) (H : Graph (m+1)) :
    (join G H).degree 0 = G.degree 0 + H.degree 0 := by
  unfold degree
  rw [List.finRange_succ,union_range n m]
  simp [List.finRange_succ,List.filter_map,List.filter_append,Function.comp_def,adj,rel]

theorem degree_left (G : Graph (n+1)) (H : Graph (m+1)) (x : Fin n) :
    (join G H).degree (x.castAdd m).succ = G.degree x.succ := by
  unfold degree
  rw [List.finRange_succ,union_range n m]
  simp [List.finRange_succ,List.filter_cons,List.filter_map,List.filter_append,Function.comp_def,adj,rel] <;> split <;> simp

theorem degree_right (G : Graph (n+1)) (H : Graph (m+1)) (y : Fin m) :
    (join G H).degree (y.natAdd n).succ = H.degree y.succ := by
  unfold degree
  rw [List.finRange_succ,union_range n m]
  simp [List.finRange_succ,List.filter_cons,List.filter_map,List.filter_append,Function.comp_def,adj,rel] <;> split <;> simp

end Glue

/-- Identify the first vertices of two planar realizations. -/
theorem wedge {a b : Nat} {d e : List Nat}
    (hp : Planaric (a::d)) (hq : Planaric (b::e)) :
    Planaric ((a+b)::(d++e)) := by
  obtain ⟨G,gd,pg⟩ := hp
  obtain ⟨H,hd,ph⟩ := hq
  have p := planaric_profile (Glue.planar (n:=d.length) (m:=e.length) pg ph)
  have row : List.ofFn (Glue.join (n:=d.length) (m:=e.length) G H).degree =
      (a+b)::(d++e) := by
    rw [List.ofFn_succ, Glue.degree_apex, gd, hd]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn]
      by_cases l : i < d.length
      · rw [List.getElem_append_left l]
        exact (Glue.degree_left (n:=d.length) (m:=e.length) G H ⟨i,l⟩).trans (gd _)
      · rw [List.getElem_append_right (Nat.le_of_not_gt l)]
        let x : Fin e.length := ⟨i-d.length,by simp at hi; omega⟩
        have same : (x.natAdd d.length).val=i := by dsimp [x]; omega
        have eqf : (⟨i,by simpa using hi⟩ : Fin (d.length+e.length)) =
            x.natAdd d.length := Fin.ext same.symm
        rw [eqf]
        exact (Glue.degree_right (n:=d.length) G H x).trans (hd _)
  exact row ▸ p

/-- Connect the first vertices of disjoint planar realizations by one edge.
This is a vertex sum at the new endpoint of an extra leaf. -/
theorem bridge {a b : Nat} {d e : List Nat}
    (hp : Planaric (a::d)) (hq : Planaric (b::e)) :
    Planaric ((a+1)::(b+1)::(d++e)) := by
  have h : Planaric (1 :: (b+1) :: e) := by
    obtain ⟨H,hd,ph⟩ := hq
    refine ⟨H.withLeaf 0,?_,withLeaf_planar ph 0⟩
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · simp
    · rw [withLeaf_old_degree,hd]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.succ_ne_zero]
  apply (planaric_perm (List.Perm.cons (a+1) (List.perm_middle (a:=b+1) (l₁:=d) (l₂:=e)))).mp
  exact wedge hp h

end HalfBound
