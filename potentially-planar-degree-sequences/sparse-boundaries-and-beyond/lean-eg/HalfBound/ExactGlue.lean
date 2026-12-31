import HalfBound.LowIcosa
import HalfBound.ExactPayments
import SparseBoundary.GraphUnion

/-!
# Retained-edge icosahedral sums

A forbidden minor has all its branch sets away from a two-vertex separator
on a common side. The sets at the separator can then be projected onto
that side since both sides contain the separator edge.
-/
namespace HalfBound
open SparseBoundary Graph
open private ico rows from HalfBound.LowIcosa
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

namespace EdgeSum
variable {n m k : ℕ}

private def Robust (R : Fin k → Fin k → Bool) :=
  ∀ i j p q, i ≠ p → i ≠ q → j ≠ p → j ≠ q → i = j ∨ R i j = true ∨
    ∃ t, t ≠ p ∧ t ≠ q ∧ R i t = true ∧ R t j = true

private theorem split_minor {F : Graph n} {R : Fin k → Fin k → Bool}
    {s} (model : F.minorTest R s = true) (free : ∀ i j, ∃ v : Fin k, v ≠ i ∧ v ≠ j) (paths : Robust R)
    (a b : Fin n) (P : Fin n → Prop)
    (invariant : ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      F.adj x y = true → (P x ↔ P y)) :
    (∀ i, ∀ x ∈ s i, ¬P x → a ∈ s i ∨ b ∈ s i) ∨
    (∀ i, ∀ x ∈ s i, P x → a ∈ s i ∨ b ∈ s i) := by
  classical
  obtain ⟨hc,hd,hl⟩ := bag_data model
  have owner (z : Fin n) (base : Fin k) :
      ∃ p, (∀ i, i ≠ p → ∀ x ∈ s i, x ≠ z) ∧ (z ∈ s p ∨ p = base) := by
    by_cases ha : ∃ p, z ∈ s p
    · obtain ⟨p,hp⟩ := ha
      exact ⟨p,fun i hi x hx h => hd i p hi z (h ▸ hx) hp,Or.inl hp⟩
    exact ⟨base,fun i _ x hx h => ha ⟨i,h ▸ hx⟩,Or.inr rfl⟩
  have between (i j : Fin k) (hi : a ∉ s i) (hi' : b ∉ s i)
      (hj : a ∉ s j) (hj' : b ∉ s j) (x : Fin n) (hx : x ∈ s i)
      (y : Fin n) (hy : y ∈ s j) : P x ↔ P y := by
    have uniform (u) (au : a ∉ s u) (bu : b ∉ s u) :=
      uniform_bag (hc u) P (fun l hl r hr =>
        invariant l r (fun e => au (e ▸ hl)) (fun e => bu (e ▸ hl))
          (fun e => au (e ▸ hr)) (fun e => bu (e ▸ hr)))
    have crossing (u v) (au : a ∉ s u) (bu : b ∉ s u)
        (av : a ∉ s v) (bv : b ∉ s v) (e : R u v=true)
        (l) (ll : l ∈ s u) (r) (rr : r ∈ s v) : P l ↔ P r := by
      obtain ⟨t,ht,z,hz,tz⟩ := hl u v e
      exact (uniform u au bu l ll t ht).trans
        ((invariant t z (fun e => au (e ▸ ht)) (fun e => bu (e ▸ ht))
          (fun e => av (e ▸ hz)) (fun e => bv (e ▸ hz)) tz).trans (uniform v av bv z hz r rr))
    by_cases eq : i=j
    · subst j; exact uniform i hi hi' _ hx _ hy
    obtain ⟨dummy,di,dj⟩ := free i j
    obtain ⟨p,hp,op⟩ := owner a dummy
    obtain ⟨q,hq,oq⟩ := owner b dummy
    have ip : i ≠ p := by rintro rfl; exact op.elim hi (Ne.symm di)
    have iq : i ≠ q := by rintro rfl; exact oq.elim hi' (Ne.symm di)
    have jp : j ≠ p := by rintro rfl; exact op.elim hj (Ne.symm dj)
    have jq : j ≠ q := by rintro rfl; exact oq.elim hj' (Ne.symm dj)
    rcases paths i j p q ip iq jp jq with f|e|⟨u,up,uq,iu,uj⟩
    · contradiction
    · exact crossing i j hi hi' hj hj' e x hx y hy
    obtain ⟨_,_,z,hz,_⟩ := hl i u iu
    have au : a ∉ s u := fun h => hp _ up _ h rfl
    have bu : b ∉ s u := fun h => hq _ uq _ h rfl
    exact (crossing i u hi hi' au bu iu x hx z hz).trans
      (crossing u j au bu hj hj' uj z hz y hy)
  by_cases fail : ∃ i, ∃ x ∈ s i, ¬P x ∧ a ∉ s i ∧ b ∉ s i
  · obtain ⟨i,x,hx,xp,ai,bi⟩ := fail
    right; intro j y hy yp; by_contra no
    exact xp ((between i j ai bi (fun e => no (.inl e)) (fun e => no (.inr e)) x hx y hy).mpr yp)
  left; intro i x hx xp; by_contra no
  exact fail ⟨i,x,hx,xp,fun e => no (.inl e),fun e => no (.inr e)⟩


private theorem project {F : Graph n} {G : Graph m} {R : Fin k → Fin k → Bool} {s}
    (model : F.minorTest R s = true) (ir : ∀ i,R i i=false)
    (a b : Fin n) (P : Fin n → Prop) (A : P a) (B : P b) (f : Fin n → Fin m)
    (inj : ∀ x y, P x → P y → f x = f y → x=y)
    (ab : G.adj (f a) (f b) = true)
    (old : ∀ x y, P x → P y → F.adj x y = true → G.adj (f x) (f y) = true)
    (sep : ∀ x y, ¬P x → P y → F.adj x y = true → y=a ∨ y=b)
    (anchor : ∀ i, ∀ x ∈ s i, ¬P x → a ∈ s i ∨ b ∈ s i) :
    ∃ bags, G.minorTest R bags = true := by
  classical
  let z := fun x => if P x then x else if ∃ i, x ∈ s i ∧ b ∈ s i then b else a
  have inside (x) : P (z x) := by
    unfold z; split
    · assumption
    split <;> assumption
  have retain (x) (px : P x) : z x = x := ite_eq_left px
  have ends (x) (px : ¬P x) : z x = a ∨ z x = b := by
    unfold z; rw [ite_eq_right px]; split <;> simp
  have belongs (x i) (h : x ∈ s i) : z x ∈ s i := by
    unfold z
    split
    · exact h
    · rename_i nx; split
      · rename_i hit
        obtain ⟨j,hj,bj⟩ := hit
        have e : i=j := by by_contra ne; exact (bag_data model).2.1 i j ne x h hj
        exact e.symm ▸ bj
      · rename_i miss
        exact (anchor i x h nx).resolve_right (fun e => miss ⟨i,h,e⟩)
  have both (x y) (xx : z x=a ∨ z x=b) (yy : z y=a ∨ z y=b) :
      f (z x) = f (z y) ∨ G.adj (f (z x)) (f (z y)) = true := by
    have ba := (G.adj_comm _ _).trans ab
    rcases xx with h|h <;> rcases yy with l|l <;> rw [h,l] <;> simp [ab,ba]
  apply transfer_minor ir s model (fun x => f (z x))
  · intro x y e
    by_cases px : P x <;> by_cases py : P y
    · rw [retain _ px,retain _ py]; exact .inr (old _ _ px py e)
    · apply both _ _ _ (ends _ py)
      rw [retain _ px]; exact sep _ _ py px ((F.adj_comm _ _).trans e)
    · apply both _ _ (ends _ px)
      rw [retain _ py]; exact sep _ _ px py e
    · exact both _ _ (ends _ px) (ends _ py)
  · intro i j ne x hx y hy eq
    have h := inj _ _ (inside x) (inside y) eq
    exact (bag_data model).2.1 i j ne (z y) (h ▸ belongs x i hx) (belongs y j hy)

private def link (u v x : Fin n) (i : Fin 10) :=
  if x=u then ico.adj 0 i.succ.succ else if x=v then ico.adj 1 i.succ.succ else false

private def rel (G : Graph n) (u v : Fin n) : Fin (n+10) → Fin (n+10) → Bool :=
  Fin.addCases
    (fun x => Fin.addCases (G.adj x) (link u v x))
    (fun i => Fin.addCases (fun x => link u v x i) (fun j => ico.adj i.succ.succ j.succ.succ))

private def join (G : Graph n) (u v : Fin n) : Graph (n+10) := ofRelation (rel G u v)

private theorem adj (G : Graph n) (u v : Fin n) (x y : Fin (n+10)) :
    (join G u v).adj x y = rel G u v x y := by
  apply adj_ofRelation
  · intro i j
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) j <;>
      simp [rel,G.adj_comm,ico.adj_comm]
  · intro i
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;> simp [rel]

private theorem planar {G : Graph n} {u v : Fin n} (hp : G.Planar) (he : G.adj u v=true) :
    (join G u v).Planar := by
  let F := join G u v
  let a := u.castAdd 10
  let b := v.castAdd 10
  let P := fun x : Fin (n+10) => x.val < n
  let Q := fun x : Fin (n+10) => ¬P x ∨ x=a ∨ x=b
  have ne : u ≠ v := by rintro rfl; simp at he
  have A : P a := u.isLt
  have B : P b := v.isLt
  have sep (x y : Fin (n+10)) (nx : ¬P x) (py : P y) (e : F.adj x y=true) :
      y=a ∨ y=b := by
    revert nx py e
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) y <;>
      simp [P,F,a,b,adj,rel,link]
    grind
  have inv (x y) (xa : x≠a) (xb : x≠b) (ya : y≠a) (yb : y≠b)
      (e : F.adj x y=true) : P x ↔ P y := by
    constructor
    · intro px; by_contra ny
      exact (sep y x ny px ((F.adj_comm _ _).trans e)).elim xa xb
    · intro py; by_contra nx
      exact (sep x y nx py e).elim ya yb
  let f : Fin (n+10) → Fin n := Fin.addCases id (fun _ => u)
  let g : Fin (n+10) → Fin 12 :=
    Fin.addCases (fun x => if x=u then 0 else 1) (fun j => j.succ.succ)
  have parts (x) (h : Q x) : x=a ∨ x=b ∨ ∃ i : Fin 10, x=i.natAdd n := by
    rcases h with right|rfl|rfl
    · right; right
      revert right
      refine Fin.addCases (fun i => ?_) (fun i => ?_) x
      · simp [P]
      exact fun _ => ⟨i,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
  have pull {k : ℕ} {R : Fin k → Fin k → Bool} (ir : ∀ i, R i i=false)
      (free : ∀ i j, ∃ v : Fin k, v ≠ i ∧ v ≠ j) (rob : Robust R)
      (s) (h : F.minorTest R s=true) :
      (∃ bags,G.minorTest R bags=true) ∨ (∃ bags,ico.minorTest R bags=true) := by
    rcases split_minor h free rob a b P inv with left|right
    · left
      apply project h ir a b P A B f _ _ _ sep left
      · intro x y
        refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;>
          refine Fin.addCases (fun j => ?_) (fun j => ?_) y <;> simp [P,f]
      · simpa [f,a,b] using he
      · intro x y
        refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;>
          refine Fin.addCases (fun j => ?_) (fun j => ?_) y <;> simp [P,f,F,adj,rel]
    · right
      apply project h ir a b Q (by simp [Q]) (by simp [Q]) g
      · intro x y xx yy
        have h0 : ∀ i : Fin 10, 0 ≠ i.succ.succ := by decide
        have h1 : ∀ i : Fin 10, 1 ≠ i.succ.succ := by decide
        have i1 : ∀ i : Fin 10, i.succ.succ ≠ 1 := by decide
        rcases parts x xx with rfl|rfl|⟨i,rfl⟩ <;>
          rcases parts y yy with rfl|rfl|⟨j,rfl⟩ <;>
          simp [g,a,b,ne.symm,h0,h1,i1]
      · have e : ico.adj 0 1 = true := by decide
        simpa [g,a,b,Ne.symm ne] using e
      · intro x y
        have e : ico.adj 0 1 = true := by decide
        intro xx yy
        rcases parts x xx with rfl|rfl|⟨i,rfl⟩ <;>
          rcases parts y yy with rfl|rfl|⟨j,rfl⟩ <;>
          simp [g,a,b,F,adj,rel,link,ne.symm,ico.adj_comm,e]
      · intro x y nx qy e
        rcases qy with ny|r
        · have px : P x := by by_contra no; exact nx (.inl no)
          exact False.elim (nx (.inr (sep y x ny px ((F.adj_comm _ _).trans e))))
        · exact r
      · intro i x hx nx
        apply right i x hx
        by_contra no
        exact nx (.inl no)
  have hico : ico.Planar :=
    planar_of_step_check (rows:=rows) (by decide) ContractionLayer11.known (by decide +kernel)
  exact ⟨fun ⟨s,h⟩ => (pull (by decide) (by decide) (by unfold Robust; decide) s h).elim hp.1 hico.1,
    fun ⟨s,h⟩ => (pull (by decide) (by decide) (by unfold Robust; decide) s h).elim hp.2 hico.2⟩

private theorem old_degree (G : Graph n) (u v x : Fin n) :
    (join G u v).degree (x.castAdd 10) = G.degree x + (if x=u ∨ x=v then 4 else 0) := by
  have left : ((List.finRange 10).filter (fun i => ico.adj 0 i.succ.succ)).length = 4 :=
    by decide +kernel
  have right : ((List.finRange 10).filter (fun i => ico.adj 1 i.succ.succ)).length = 4 :=
    by decide +kernel
  unfold degree
  rw [union_range n 10]
  by_cases a : x=u
  · simp [List.filter_append,List.filter_map,Function.comp_def,adj,rel,link,a,left]
  by_cases b : x=v
  · subst x
    simp [List.filter_append,List.filter_map,Function.comp_def,adj,rel,link,a,right]
  simp [List.filter_append,List.filter_map,Function.comp_def,adj,rel,link,a,b]

private theorem link_count {u v : Fin n} (ne : u ≠ v) (i : Fin 10) :
    ((List.finRange n).filter (fun x => link u v x i)).length =
      (ico.adj 0 i.succ.succ).toNat + (ico.adj 1 i.succ.succ).toNat := by
  let s := (List.finRange n).filter (fun x => link u v x i)
  let t := [u,v].filter (fun x => link u v x i)
  have p : s.Perm t := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (List.Pairwise.filter _ (by simp [ne] : [u,v].Nodup))).mpr ?_
    intro x
    simp [link,List.filter_cons,List.mem_finRange]
    grind
  rw [p.length_eq]
  simp [t,List.filter_cons,link,ne.symm]
  cases ico.adj 0 i.succ.succ <;> cases ico.adj 1 i.succ.succ <;> simp

private theorem new_degree (G : Graph n) {u v : Fin n} (ne : u ≠ v) (i : Fin 10) :
    (join G u v).degree (i.natAdd n) = 5 := by
  have count : ∀ j : Fin 10, (ico.adj 0 j.succ.succ).toNat+(ico.adj 1 j.succ.succ).toNat+
      ((List.finRange 10).filter (fun r => ico.adj j.succ.succ r.succ.succ)).length=5 :=
    by decide +kernel
  unfold degree
  rw [union_range n 10]
  simpa [List.filter_append,List.filter_map,Function.comp_def,adj,rel,link_count ne i] using count i

private theorem split_map (f : Fin (n+10) → ℕ) :
    Finset.univ.val.map f =
      Finset.univ.val.map (f ∘ Fin.castAdd 10) + Finset.univ.val.map (f ∘ Fin.natAdd n) := by
  have row (m) (g : Fin m → ℕ) :
      Finset.univ.val.map g = ((List.finRange m).map g : Multiset ℕ) := by
    simp [List.ofFn_eq_map]
  rw [row,row,row,union_range n 10,List.map_append,List.map_map,List.map_map,← Multiset.coe_add]

end EdgeSum
open EdgeSum

/-- Retain the common edge while gluing one icosahedron. The remaining
payment on this edge can now be made by any patch with the given profile. -/
theorem add_ico {n} {G : Graph n} {u v : Fin n} {k : ℕ} {d : Multiset ℕ}
    (step : ∀ {m} {H : Graph m} {a b : Fin m}, H.Planar → H.adj a b=true →
      Nonempty (Patch H a b k d)) (hp : G.Planar) (he : G.adj u v=true) :
    Nonempty (Patch G u v (4+k) (Multiset.replicate 10 5 + d)) := by
  have ne : u ≠ v := by rintro rfl; simp at he
  have old (x y : Fin n) : (join G u v).adj (x.castAdd 10) (y.castAdd 10) = G.adj x y :=
    by simp [EdgeSum.adj,rel]
  obtain ⟨p⟩ := step (planar hp he) (a := u.castAdd 10) (b := v.castAdd 10)
    ((old _ _).trans he)
  refine ⟨⟨p.n',p.H,p.f ∘ Fin.castAdd 10,p.inj.comp (Fin.castAdd_injective _ _),
    ?_,?_,p.plane,?_⟩⟩
  · intro i j h hne
    exact p.keep _ _ ((old _ _).trans h) (by simpa using hne)
  · intro i
    simp only [Function.comp_apply,p.deg,old_degree,Fin.castAdd_inj]
    split <;> omega
  · have extra : Finset.univ.val.map ((p.H.degree ∘ p.f) ∘ Fin.natAdd n) =
        Multiset.replicate 10 5 := by
      apply Multiset.eq_replicate.mpr
      refine ⟨by simp,?_⟩
      intro x hx
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      have out (j : Fin n) : i.natAdd n ≠ j.castAdd 10 := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      simp [p.deg,out,new_degree G ne i]
    rw [p.extra,split_map,extra,add_assoc]
    rfl

theorem glue_law : GlueLaw := by
  intro k a b c t step n G u v hp he
  have h := add_ico step hp he
  unfold extrasD at *
  rw [Multiset.replicate_add]
  convert h using 1
  ac_rfl

end HalfBound

