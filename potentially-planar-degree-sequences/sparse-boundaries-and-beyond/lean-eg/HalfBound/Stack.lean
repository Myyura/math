import SparseBoundary.GraphCliqueSum

/-!
# Stacking on a triangle containing a vertex of degree at most three

We work directly with the forbidden minors in Graph.Planar. A bag meeting
the new point can usually be contracted onto a corner. If that bag is a
singleton in a K₃,₃ model, the three corners are in three bags on the
opposite shore. The low-degree corner can then be moved into the new
point's role, after dropping its unused edges to the other two corners.
-/

namespace HalfBound

set_option maxSynthPendingDepth 64
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000
open SparseBoundary SparseBoundary.Graph

def triple (a b c i : Fin n) : Bool := pairRow a b i || i == c

theorem stack_new {H : Graph n} {a b c : Fin n} (ab : H.adj a b = true)
    (ac : H.adj a c = true) (bc : H.adj b c = true) :
    (adjoinRow (triple a b c) H).degree 0 = 3 := by
  rw [degree_adjoin_zero]
  have cab : a ≠ b := by rintro rfl; simp at ab
  have cac : a ≠ c := by rintro rfl; simp at ac
  have cbc : b ≠ c := by rintro rfl; simp at bc
  have nd := List.Pairwise.filter (triple a b c) (List.nodup_finRange n)
  have p : ((List.finRange n).filter (triple a b c)).Perm [a,b,c] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp [cab,cac,cbc])).mpr
    intro x
    simp [triple,pairRow,List.mem_finRange,or_assoc]
  exact p.length_eq

theorem stack_old (H : Graph n) (a b c i : Fin n) :
    (adjoinRow (triple a b c) H).degree i.succ =
      H.degree i + (triple a b c i).toNat := degree_adjoin_succ ..

namespace Stack

private theorem connected_preserved {G F : Graph n} (s : List (Fin n))
    (hc : G.connected s = true)
    (keep : ∀ x ∈ s, ∀ y ∈ s, G.adj x y = true → F.adj x y = true) :
    F.connected s = true := by
  match s with
  | [] => simp [connected] at hc
  | [_] => rfl
  | x::y::t =>
    obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp ha
    refine Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨w,hw,?_⟩, ?_⟩
    · exact keep x (by simp) w (List.mem_cons_of_mem _ hw) edge
    · exact connected_preserved _ ht (fun u hu v hv =>
        keep u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))

/-- Edges not used inside bags or between required pairs of bags may be
discarded. This allows us to use weak homomorphisms on just those edges. -/
theorem local_transfer {G : Graph n} {H : Graph m} {R : Fin k → Fin k → Bool} {s}
    (irr : ∀ i, R i i = false) (hs : G.minorTest R s = true) (f : Fin n → Fin m)
    (hom : ∀ i j, i=j ∨ R i j = true → ∀ x ∈ s i, ∀ y ∈ s j, G.adj x y=true →
      f x=f y ∨ H.adj (f x) (f y)=true)
    (sep : ∀ i j, i ≠ j → ∀ x ∈ s i, ∀ y ∈ s j, f x ≠ f y) :
    ∃ bags, H.minorTest R bags = true := by
  let rel (x y : Fin n) := (x != y) && ((f x == f y) || H.adj (f x) (f y))
  let F := ofRelation rel
  have adj (x y) : F.adj x y = rel x y := by
    apply adj_ofRelation
    · intro i j
      unfold rel
      rw [H.adj_comm, bne_comm]
      have he : (f i == f j) = (f j == f i) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact eq_comm
      rw [he]
    · intro i; simp [rel]
  have keep (i j) (h : i=j ∨ R i j=true) (x) (hx : x∈s i) (y) (hy : y∈s j)
      (e : G.adj x y=true) : F.adj x y=true := by
    have ne : x≠y := by rintro rfl; simp at e
    simpa [adj,rel,ne] using hom i j h x hx y hy e
  obtain ⟨hc,hd,hl⟩ := bag_data hs
  have model : F.minorTest R s = true := by
    simp only [minorTest, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff]
    intro i
    refine ⟨connected_preserved _ (hc i) (keep i i (Or.inl rfl)), fun j => ⟨?_,?_⟩⟩
    · by_cases eq : i=j
      · exact Or.inl eq
      · exact Or.inr (by simpa [disjoint,List.all_eq_true] using hd i j eq)
    · by_cases e : R i j = true
      · obtain ⟨x,hx,y,hy,edge⟩ := hl i j e
        exact Or.inr (List.any_eq_true.mpr ⟨x,hx,List.any_eq_true.mpr
          ⟨y,hy,keep i j (Or.inr e) _ hx _ hy edge⟩⟩)
      · exact Or.inl e
  apply transfer_minor irr s model f _ sep
  intro x y e
  simp [adj,rel] at e
  exact e.2

private theorem isolated {G : Graph n} {w : Fin n} {s : List (Fin n)}
    (hc : G.connected s = true) (hw : w∈s) (no : ∀ x ∈ s, G.adj w x ≠ true) :
    ∀ x ∈ s, x=w := by
  have every := uniform_bag hc (fun x => x=w) (by
    intro x hx y hy e
    exact ⟨fun eq => (no y hy (eq ▸ e)).elim,
      fun eq => (no x hx (eq ▸ ((G.adj_comm _ _).trans e))).elim⟩)
  exact fun x hx => (every _ hw x hx).mp rfl

private def Three (R : Fin k → Fin k → Bool) : Prop :=
  ∀ i, ∃ j p q, j ≠ p ∧ j ≠ q ∧ p ≠ q ∧
    R i j = true ∧ R i p = true ∧ R i q = true

/-- Once the full neighbourhood of i fits in three bags, vertices in
distinct bags of this neighbourhood have no required links between them. -/
private def Shore (R : Fin k → Fin k → Bool) : Prop :=
  ∀ i j p q, j ≠ p → j ≠ q → p ≠ q →
    R i j = true → R i p = true → R i q = true →
    (∀ u, R i u = true → u=j ∨ u=p ∨ u=q) →
    R j p = false ∧ R j q = false

private theorem cover_three {G : Graph n} {R : Fin k → Fin k → Bool} {s}
    (hs : G.minorTest R s = true) (three : Three R) (i : Fin k)
    (a b c : Fin n) (meet : ∀ j, R i j = true → a ∈ s j ∨ b ∈ s j ∨ c ∈ s j) :
    ∃ j, R i j = true ∧ a ∈ s j := by
  classical
  by_cases h : ∃ j, R i j = true ∧ a ∈ s j
  · exact h
  have two (j) (e : R i j=true) := (meet j e).resolve_left (fun y => h ⟨j,e,y⟩)
  obtain ⟨j,p,q,hjp,hjq,hpq,ej,ep,eq⟩ := three i
  have d := (bag_data hs).2.1
  rcases two j ej with a₁|a₁ <;> rcases two p ep with a₂|a₂ <;> rcases two q eq with a₃|a₃
  all_goals first | exact (d j p hjp _ a₁ a₂).elim | exact (d j q hjq _ a₁ a₃).elim
                  | exact (d p q hpq _ a₂ a₃).elim

private theorem direct {G : Graph (n+1)} {H : Graph n} {R : Fin k → Fin k → Bool} {s}
    (hs : G.minorTest R s=true) (irr : ∀ i, R i i=false)
    (old : ∀ x y : Fin n, G.adj x.succ y.succ=true → H.adj x y=true)
    (u : Fin n) (keep : ∀ i, 0 ∈ s i → u.succ ∈ s i)
    (nbr : ∀ v : Fin n, G.adj 0 v.succ=true → u=v ∨ H.adj u v=true) :
    ∃ bags, H.minorTest R bags=true := by
  let f : Fin (n+1) → Fin n := Fin.cases u id
  apply transfer_minor irr s hs f
  · intro x y
    refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) y
    · exact fun _ => Or.inl rfl
    · exact nbr j
    · intro e
      exact (nbr i ((G.adj_comm _ _).trans e)).imp Eq.symm ((H.adj_comm _ _).trans ·)
    · exact fun e => Or.inr (old i j e)
  · intro i j hij x hx y hy eq
    have back (z : Fin (n+1)) (p) : z ∈ s p → (f z).succ ∈ s p :=
      Fin.cases (keep p) (fun _ h => h) z
    exact (bag_data hs).2.1 i j hij _ (back x i hx) (eq ▸ back y j hy)

/-- The low corner c may have an exterior neighbour d. If it does not
share a bag with d, its bag is a singleton and cannot reach two further
distinct bags. -/
private theorem outside {G : Graph (n+1)} {R : Fin k → Fin k → Bool} {s}
    (hs : G.minorTest R s=true) (three : Three R)
    (j : Fin k) {c d : Fin n} (hc : c.succ ∈ s j)
    (inside : ∀ x ∈ s j, G.adj c.succ x = true → x=d.succ)
    (exit : ∃ i, ∀ l, l ≠ i → R j l=true → ∀ y ∈ s l, G.adj c.succ y=true → y=d.succ) :
    d.succ ∈ s j ∧ G.adj c.succ d.succ=true := by
  classical
  by_cases has : ∃ y ∈ s j, G.adj c.succ y=true
  · obtain ⟨y,hy,e⟩ := has
    have eq := inside y hy e
    subst y
    exact ⟨hy,e⟩
  obtain ⟨i,exit⟩ := exit
  obtain ⟨conn,disj,link⟩ := bag_data hs
  have one := isolated (conn j) hc (fun x hx e => has ⟨x,hx,e⟩)
  have hit (l) (h : R j l=true) : l=i ∨ d.succ ∈ s l := by
    by_cases eq : l=i
    · exact Or.inl eq
    obtain ⟨x,hx,y,hy,e⟩ := link j l h
    rw [one _ hx] at e
    exact Or.inr ((exit l eq h y hy e) ▸ hy)
  obtain ⟨l,p,q,lp,lq,pq,el,ep,eq⟩ := three j
  have h₁ := disj l p lp d.succ
  have h₂ := disj l q lq d.succ
  have h₃ := disj p q pq d.succ
  rcases hit l el with ll|ll <;> rcases hit p ep with pp|pp <;> rcases hit q eq with qq|qq <;> grind

private theorem reroute {G : Graph (n+1)} {H : Graph n} {R : Fin k → Fin k → Bool} {s}
    (hs : G.minorTest R s=true) (irr : ∀ i, R i i=false)
    (symm : ∀ i j, R i j = R j i)
    (old : ∀ x y : Fin n, G.adj x.succ y.succ=true → H.adj x y=true)
    {c d : Fin n} (cd : H.adj c d=true)
    (newEdges : ∀ u : Fin n, G.adj 0 u.succ=true → u=c ∨ H.adj c u=true)
    (keep : ∀ j, c.succ ∈ s j → d.succ ∈ s j)
    (only : ∀ j l, j=l ∨ R j l=true → c.succ ∈ s j →
      ∀ v : Fin n, v.succ ∈ s l → G.adj c.succ v.succ=true → v=d) :
    ∃ bags, H.minorTest R bags=true := by
  let f : Fin (n+1) → Fin n := Fin.cases c (fun u => if u=c then d else u)
  have dc : d≠c := by rintro rfl; simp at cd
  have atNew (u : Fin n) (e : G.adj 0 u.succ=true) :
      f 0 = f u.succ ∨ H.adj (f 0) (f u.succ)=true := by
    rcases newEdges u e with eq|adj
    · simp [f,eq,cd]
    · have ne : u ≠ c := by rintro rfl; simp at adj
      simp [f,ne,adj]
  apply local_transfer irr hs f
  · intro j l jl x
    refine Fin.cases ?_ (fun u => ?_) x <;> intro hx y <;> refine Fin.cases ?_ (fun v => ?_) y
    · exact fun _ _ => Or.inl rfl
    · exact fun _ e => atNew v e
    · intro _ e
      exact (atNew u ((G.adj_comm _ _).trans e)).imp Eq.symm ((H.adj_comm _ _).trans ·)
    · intro hy e
      by_cases uc : u=c
      · subst u
        have vd := only j l jl hx v hy e
        simp [f,vd,dc]
      by_cases vc : v=c
      · subst v
        have lj := jl.imp Eq.symm ((symm _ _).trans ·)
        have ud := only l j lj hy u hx ((G.adj_comm _ _).trans e)
        simp [f,ud,dc]
      simp [f,uc,vc,old u v e]
  · intro i j ij x hx y hy eq
    have back (z : Fin (n+1)) (p) : z ∈ s p →
        (f z=c ∧ z=0) ∨ (f z≠c ∧ (f z).succ ∈ s p) := by
      refine Fin.cases (fun _ => Or.inl ⟨rfl,rfl⟩) (fun w h => ?_) z
      by_cases wc : w=c
      · subst w; simp [f,dc,keep p h]
      · simp [f,wc,h]
    have disj := (bag_data hs).2.1 i j ij
    rcases back x i hx with ⟨xc,x0⟩|⟨xc,wx⟩ <;> rcases back y j hy with ⟨yc,y0⟩|⟨yc,wy⟩
    · exact disj x hx ((x0.trans y0.symm) ▸ hy)
    · exact yc (eq.symm.trans xc)
    · exact xc (eq.trans yc)
    · exact disj _ wx (eq ▸ wy)

private theorem pull {G : Graph (n+1)} {H : Graph n} {a b c : Fin n}
    (ab : H.adj a b=true) (ac : H.adj a c=true) (bc : H.adj b c=true)
    (few : ∃ d : Fin n, ∀ i, H.adj c i = true → i=a ∨ i=b ∨ i=d)
    (old : ∀ x y : Fin n, G.adj x.succ y.succ=true → H.adj x y=true)
    (only : ∀ w, G.adj 0 w=true → w=a.succ ∨ w=b.succ ∨ w=c.succ)
    {R : Fin k → Fin k → Bool} (irr : ∀ i, R i i=false)
    (symm : ∀ i j, R i j=R j i) (three : Three R) (shore : Shore R)
    (s) (hs : G.minorTest R s=true) : ∃ bags, H.minorTest R bags=true := by
  classical
  obtain ⟨conn,disj,link⟩ := bag_data hs
  have unique {i j} {x} (u : x∈s i) (v : x∈s j) : i=j :=
    Classical.byContradiction fun ne => disj i j ne x u v
  have oldOnly (v : Fin n) (e : G.adj 0 v.succ=true) : v=a ∨ v=b ∨ v=c := by
    simpa using only _ e
  have across {u v} (p : u=a ∨ u=b ∨ u=c) (q : v=a ∨ v=b ∨ v=c) :
      u=v ∨ H.adj u v=true := by
    have ba := (H.adj_comm _ _).trans ab
    have ca := (H.adj_comm _ _).trans ac
    have cb := (H.adj_comm _ _).trans bc
    rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;> simp_all only [true_or,
      or_true]
  by_cases occupied : ∃ i, 0 ∈ s i
  · obtain ⟨i,hi⟩ := occupied
    by_cases paired : ∃ u : Fin n, u.succ ∈ s i ∧ (u=a ∨ u=b ∨ u=c)
    · obtain ⟨u,hu,pu⟩ := paired
      exact direct hs irr old u (fun j hj => (unique hi hj) ▸ hu)
        (fun v e => across pu (oldOnly v e))
    have single := isolated (conn i) hi (by
      intro x hx e
      rcases only x e with rfl|rfl|rfl
      · exact paired ⟨a,hx,Or.inl rfl⟩
      · exact paired ⟨b,hx,Or.inr (Or.inl rfl)⟩
      · exact paired ⟨c,hx,Or.inr (Or.inr rfl)⟩)
    have cover (j) (e : R i j=true) : a.succ ∈ s j ∨ b.succ ∈ s j ∨ c.succ ∈ s j := by
      obtain ⟨x,hx,y,hy,xy⟩ := link i j e
      rw [single x hx] at xy
      rcases only _ xy with rfl|rfl|rfl
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hy)
    obtain ⟨p, ep, ap⟩ := cover_three hs three i _ _ _ cover
    obtain ⟨q, eq, bq⟩ := cover_three hs three i b.succ a.succ c.succ (fun j e => by
      simpa only [or_left_comm] using cover j e)
    obtain ⟨j, ej, cj⟩ := cover_three hs three i c.succ a.succ b.succ (fun j e => by
      simpa only [or_comm, or_left_comm, or_assoc] using cover j e)
    have alternatives (l) (e : R i l = true) : l=j ∨ l=p ∨ l=q := by
      rcases cover l e with h|h|h
      · exact Or.inr (Or.inl (unique h ap))
      · exact Or.inr (Or.inr (unique h bq))
      · exact Or.inl (unique h cj)
    have diff : j ≠ p ∧ j ≠ q ∧ p ≠ q := by
      obtain ⟨v,w,z,vw,vz,wz,hv,hw,hz⟩ := three i
      have hv' := alternatives v hv
      have hw' := alternatives w hw
      have hz' := alternatives z hz
      grind
    obtain ⟨jp,jq,pq⟩ := diff
    have noLink := shore i j p q jp jq pq ej ep eq alternatives
    obtain ⟨d,hd⟩ := few
    have forced (l) (jl : j=l ∨ R j l=true) (il : l≠i) (y) (hy : y∈s l)
        (e : G.adj c.succ y=true) : y=d.succ := by
      refine Fin.cases ?_ (fun u hu edge => ?_) y hy e
      · exact fun h _ => (il (unique h hi)).elim
      rcases hd u (old _ _ edge) with rfl|rfl|rfl
      · have same := unique hu ap
        subst l
        exact (jl.elim jp (fun bad => Bool.false_ne_true (noLink.1.symm.trans bad))).elim
      · have same := unique hu bq
        subst l
        exact (jl.elim jq (fun bad => Bool.false_ne_true (noLink.2.symm.trans bad))).elim
      · rfl
    have ji : j≠i := by intro e; subst j; rw [irr] at ej; contradiction
    obtain ⟨dj,adj⟩ := outside hs three j cj (forced j (Or.inl rfl) ji)
      ⟨i, fun l il jl => forced l (Or.inr jl) il⟩
    apply reroute hs irr symm old (old _ _ adj)
    · intro u e
      exact across (Or.inr (Or.inr rfl)) (oldOnly u e) |>.imp Eq.symm (fun he => he)
    · exact fun r cr => (unique cj cr) ▸ dj
    · intro r l rl cr v hv e
      have same := unique cr cj
      subst r
      have li : l≠i := by intro eq; subst l; exact Fin.succ_ne_zero v (single _ hv)
      exact Fin.succ_inj.mp (forced l rl li _ hv e)
  · exact direct hs irr old a (fun i h => (occupied ⟨i,h⟩).elim)
      (fun v e => across (Or.inl rfl) (oldOnly v e))

end Stack

open Stack

/-- Stacking is safe when one corner of the triangle has at most one
neighbour outside the triangle. -/
theorem stack_planar {H : Graph n} {a b c : Fin n} (hp : H.Planar)
    (ab : H.adj a b = true) (ac : H.adj a c = true) (bc : H.adj b c = true)
    (few : ∃ d : Fin n, ∀ i, H.adj c i = true → i=a ∨ i=b ∨ i=d) :
    (adjoinRow (triple a b c) H).Planar := by
  let G := adjoinRow (triple a b c) H
  have old (x y : Fin n) : G.adj x.succ y.succ=true → H.adj x y=true := by
    simp [G,incident]
  have only (w) : G.adj 0 w=true → w=a.succ ∨ w=b.succ ∨ w=c.succ := by
    refine Fin.cases ?_ (fun i => ?_) w <;> simp [G,incident,triple,pairRow,or_assoc]
  constructor
  · rintro ⟨s,hs⟩
    exact hp.1 (pull ab ac bc few old only (by decide) (by decide)
      (by unfold Three; decide) (by unfold Shore; decide) s hs)
  · rintro ⟨s,hs⟩
    exact hp.2 (pull ab ac bc few old only (by decide) (by decide)
      (by unfold Three; decide) (by unfold Shore; decide) s hs)

end HalfBound
