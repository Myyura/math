import HalfBound.Delay
import HalfBound.Patch

/-!
A mixed strip on an existing edge. A cubic tip is kept available for
stacking. Two steps leave adjacent fours, and adding a parallel two-edge
path between them turns them into two fives without changing the new tip.
The proof uses the graph operations for the forbidden-minor definition.
-/

namespace HalfBound
open SparseBoundary SparseBoundary.Graph PlanarDegreeSequences.EdgePatch

namespace ExactStrip
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {n b y : ℕ} {G : Graph n} {u v : Fin n}

/-- The degree of the active tip is tracked separately. -/
private structure OpenStrip (G : Graph n) (u v : Fin n) (b y : ℕ) where
  N : ℕ
  H : Graph N
  f : Fin n → Fin N
  x : Fin N
  inj : Function.Injective f
  fresh : ∀ i, f i ≠ x
  keep : ∀ i j, G.adj i j=true → H.adj (f i) (f j)=true
  left : H.adj (f u) x=true
  right : H.adj (f v) x=true
  lim : ∃ z, ∀ i, H.adj x i=true → i=f u ∨ i=f v ∨ i=z
  deg : ∀ i, H.degree (f i) =
    G.degree i + (if i=u ∨ i=v then 2+b+2*y else 0)
  tip : H.degree x=3
  plane : H.Planar
  extra : ∀ g : Fin N → ℕ,
    (∀ z, z ≠ f u → z ≠ f v → z ≠ x → g z = H.degree z) →
    Finset.univ.val.map g = g x ::ₘ
      (extrasD 1 b (2*y) y + Finset.univ.val.map (g ∘ f))

private theorem start (hp : G.Planar) (he : G.adj u v=true) :
    Nonempty (OpenStrip G u v 0 0) := by
  have hd := twins_new he true
  refine ⟨⟨n+2,twins G u v true,fun i => i.succ.succ,0,
    (Fin.succ_injective _).comp (Fin.succ_injective _), ?_, ?_, ?_, ?_, ?_, ?_,
    hd.1,twins_planar hp he true, ?_⟩⟩
  · exact fun i => Fin.succ_ne_zero _
  · intro i j h; simpa [twins,parallelPath,incident] using h
  · simp [twins,incident,pairRow]
  · simp [twins,incident,pairRow]
  · refine ⟨(0 : Fin (n+1)).succ,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · refine Fin.cases ?_ (fun z => ?_) j
      · simp
      · simp [twins,incident,pairRow]; grind
  · intro i
    rw [twins_old]
    by_cases h : i=u ∨ i=v <;> simp [pairRow,Bool.toNat,h]
  · intro g same
    have d : g (0 : Fin (n+1)).succ = 3 :=
      (same (0 : Fin (n+1)).succ ((Fin.succ_injective _).ne (Ne.symm (Fin.succ_ne_zero _)))
        ((Fin.succ_injective _).ne (Ne.symm (Fin.succ_ne_zero _))) (Fin.succ_ne_zero _)).trans hd.2
    rw [map_succ, map_succ]
    simp only [Function.comp_apply,d,extrasD,Nat.mul_zero,Multiset.replicate_zero,
      add_zero,Multiset.replicate_succ, Multiset.cons_add,zero_add]

private theorem four (he : G.adj u v=true) (r : OpenStrip G u v b y) :
    Nonempty (OpenStrip G u v (b+1) y) := by
  let A := r.f u
  let B := r.f v
  let H := adjoinRow (triple A B r.x) r.H
  have e := r.keep u v he
  refine ⟨⟨r.N+1,H,fun i => (r.f i).succ,0,(Fin.succ_injective _).comp r.inj,
    ?_, ?_, ?_, ?_, ?_, ?_, stack_new e r.left r.right,
    stack_planar r.plane e r.left r.right r.lim, ?_⟩⟩
  · exact fun i => Fin.succ_ne_zero _
  · intro i j h; simpa [H,incident] using r.keep i j h
  · simp [H,A,incident,triple,pairRow]
  · simp [H,B,incident,triple,pairRow]
  · refine ⟨r.x.succ,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [H,A,B,incident,triple,pairRow,or_assoc]
  · intro i
    simp [H,A,B,stack_old,r.deg,triple,pairRow,r.inj.eq_iff,r.fresh i,Bool.toNat]
    split <;> omega
  · intro g same
    have old : ∀ z, z ≠ r.f u → z ≠ r.f v → z ≠ r.x →
        (g ∘ Fin.succ) z = r.H.degree z := by
      intro z a c d
      rw [Function.comp_apply,same _ (by simpa using a) (by simpa using c) (Fin.succ_ne_zero _)]
      simp [H,A,B,stack_old,triple,pairRow,a,c,d,Bool.toNat]
    have x4 : (g ∘ Fin.succ) r.x = 4 := by
      rw [Function.comp_apply,same _
        (by simpa using Ne.symm (r.fresh u)) (by simpa using Ne.symm (r.fresh v))
        (Fin.succ_ne_zero _)]
      simp [H,stack_old,r.tip,triple]
    rw [map_succ,r.extra _ old,x4]
    simp only [extrasD,Multiset.replicate_succ 4,Multiset.add_cons,Multiset.cons_add]
    rfl

private theorem fives (he : G.adj u v=true) (r : OpenStrip G u v b y) :
    Nonempty (OpenStrip G u v b (y+1)) := by
  let A := r.f u
  let B := r.f v
  let P := adjoinRow (triple A B r.x) r.H
  let X : Fin (r.N+1) := 0
  let Q := adjoinRow (triple A.succ B.succ X) P
  let Y : Fin (r.N+2) := 0
  let W := Q.parallelPath r.x.succ.succ X.succ
  have e := r.keep u v he
  have hp : P.Planar := stack_planar r.plane e r.left r.right r.lim
  have e' : P.adj A.succ B.succ=true := by simpa [P,A,B,incident] using e
  have l : P.adj A.succ X=true := by simp [P,X,incident,triple,pairRow]
  have s : P.adj B.succ X=true := by simp [P,X,incident,triple,pairRow]
  have lim : ∃ z, ∀ i, P.adj X i=true → i=A.succ ∨ i=B.succ ∨ i=z := by
    refine ⟨r.x.succ,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [X]
    · simp [P,X,incident,triple,pairRow,or_assoc]
  have hq : Q.Planar := stack_planar hp e' l s lim
  have pair : Q.adj r.x.succ.succ X.succ=true := by
    simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',Q,P,X,incident,triple]
  have tip : W.degree Y.succ = 3 := by
    have d : Q.degree Y = 3 := stack_new e' l s
    rw [show W=Q.parallelPath _ _ from rfl,parallelPath_old_degree,d]
    simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',pairRow,Y,Ne.symm (Fin.succ_ne_zero _)]
  refine ⟨⟨r.N+3,W,fun i => (r.f i).succ.succ.succ,Y.succ,
    (Fin.succ_injective _).comp ((Fin.succ_injective _).comp ((Fin.succ_injective _).comp r.inj)),
    ?_, ?_, ?_, ?_, ?_, ?_, tip,parallelPath_planar hq pair, ?_⟩⟩
  · intro i; simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',Y]
  · intro i j h; simpa [W,parallelPath,Q,P,incident] using r.keep i j h
  · simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',W,Y,Q,A,parallelPath,incident,triple,pairRow]
  · simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',W,Y,Q,B,parallelPath,incident,triple,pairRow]
  · refine ⟨X.succ.succ,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',Y,W,parallelPath,incident,pairRow,Ne.symm (Fin.succ_ne_zero _)]
    · refine Fin.cases ?_ (fun z => ?_) j
      · simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',Y]
      · simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',Y,W,Q,A,B,parallelPath,incident,triple,pairRow,or_assoc]
  · intro i
    simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',W,Q,P,A,B,X,parallelPath_old_degree,stack_old,r.deg,triple,pairRow,
      r.inj.eq_iff,r.fresh i,Bool.toNat]
    split <;> omega
  · intro g same
    let f := ((g ∘ Fin.succ) ∘ Fin.succ) ∘ Fin.succ
    have old : ∀ z, z ≠ r.f u → z ≠ r.f v → z ≠ r.x → f z = r.H.degree z := by
      intro z a c d
      change g z.succ.succ.succ = _
      rw [same _ (by simpa using a) (by simpa using c) (by simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',Y])]
      simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',W,Q,P,A,B,X,parallelPath_old_degree,stack_old,triple,pairRow,a,c,d,Bool.toNat]
    have first : f r.x = 5 := by
      change g r.x.succ.succ.succ = _
      rw [same _ (by simpa using Ne.symm (r.fresh u)) (by simpa using Ne.symm (r.fresh v))
        (by simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',Y])]
      simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',W,Q,P,A,B,X,parallelPath_old_degree,stack_old,r.tip,triple,pairRow,
        Ne.symm (r.fresh u),Ne.symm (r.fresh v)]
    have second : ((g ∘ Fin.succ) ∘ Fin.succ) X = 5 := by
      change g X.succ.succ = _
      rw [same _ (by simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',X,Ne.symm (Fin.succ_ne_zero _)]) (by simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',X,Ne.symm (Fin.succ_ne_zero _)]) (by simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',Y])]
      have hX : P.degree X = 3 := stack_new e r.left r.right
      simp [-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one',W,Q,parallelPath_old_degree,stack_old,hX,triple,pairRow]
    have z : g 0 = 2 := (same _ (Ne.symm (Fin.succ_ne_zero _)) (Ne.symm (Fin.succ_ne_zero _)) (Ne.symm (Fin.succ_ne_zero _))).trans
      (parallelPath_new_degree pair)
    rw [map_succ,map_succ,map_succ,z,r.extra f old,first]
    change 2 ::ₘ g Y.succ ::ₘ ((g ∘ Fin.succ) ∘ Fin.succ) X ::ₘ
      5 ::ₘ (extrasD 1 b (2*y) y + Finset.univ.val.map (f ∘ r.f)) =
      g Y.succ ::ₘ (extrasD 1 b (2*(y+1)) (y+1) + Finset.univ.val.map (f ∘ r.f))
    rw [second,show 2*(y+1)=2*y+2 by omega]
    unfold extrasD
    rw [Multiset.replicate_succ 5,Multiset.replicate_succ 5,Multiset.replicate_succ 2]
    simp only [← Multiset.singleton_add]
    ac_rfl

/-- A single mixed strip, including both cubic endpoints. -/
private theorem joined (hp : G.Planar) (he : G.adj u v=true) (b y : ℕ) :
    ∃ p : Patch G u v (2+b+2*y) (extrasD 2 b (2*y) y),
      p.H.adj (p.f u) (p.f v) = true := by
  have available : Nonempty (OpenStrip G u v b y) := by
    induction y with
    | zero =>
      induction b with
      | zero => exact start hp he
      | succ b ih => exact four he (Classical.choice ih)
    | succ y ih => exact fives he (Classical.choice ih)
  obtain ⟨r⟩ := available
  refine ⟨⟨r.N,r.H,r.f,r.inj,fun i j h _ => r.keep i j h,r.deg,r.plane,?_⟩,r.keep u v he⟩
  rw [r.extra _ (fun _ _ _ _ => rfl),r.tip]
  unfold extrasD
  rw [show Multiset.replicate 2 (3 : ℕ) = 3 ::ₘ Multiset.replicate 1 3 from
    Multiset.replicate_succ _ _]
  simp only [← Multiset.singleton_add]
  ac_rfl

/-- The extra cubic pairs and two-edge paths can be placed one at a time.
The marked edge is retained at every stage. -/
theorem mixed (hp : G.Planar) (he : G.adj u v=true)
    (x b y t : ℕ) (ok : b+y=0 ∨ 0<x) :
    ∃ p : Patch G u v (2*x+b+2*y+t) (extrasD (2*x) b (2*y) (t+y)),
      p.H.adj (p.f u) (p.f v) = true := by
  induction t generalizing n with
  | succ t ih =>
    obtain ⟨p,hp'⟩ := ih (parallelPath_planar hp he)
      (u:=u.succ) (v:=v.succ) (by simpa [parallelPath,incident] using he)
    refine ⟨⟨p.n',p.H,p.f ∘ Fin.succ,p.inj.comp (Fin.succ_injective _),?_,?_,p.plane,?_⟩,hp'⟩
    · intro i j h hne
      exact p.keep i.succ j.succ (by simpa [parallelPath,incident] using h) (by simpa using hne)
    · intro i
      simp only [Function.comp_apply, p.deg, Fin.succ_inj, parallelPath_old_degree]
      by_cases h : i=u ∨ i=v <;> simp [pairRow,Bool.toNat,h]
      omega
    · rw [p.extra,map_succ]
      simp only [Function.comp_apply,p.deg,parallelPath_new_degree he,Ne.symm (Fin.succ_ne_zero _),
        or_self,ite_false,Nat.add_zero,extrasD,show t+1+y=t+y+1 by omega,Multiset.replicate_succ 2,
        Multiset.cons_add,Multiset.add_cons]
  | zero =>
    induction x generalizing n with
    | zero =>
      have eb : b=0 := by omega
      have ey : y=0 := by omega
      subst b y
      simp only [extrasD,Nat.mul_zero,Multiset.replicate_zero]
      exact ⟨⟨n, G, id, Function.injective_id, fun _ _ e _ => e, by simp, hp, by simp⟩,he⟩
    | succ x ih =>
      cases x with
      | zero =>
        rw [Nat.zero_add y]
        exact joined hp he b y
      | succ x =>
        obtain ⟨p,hp'⟩ := ih (.inr (Nat.succ_pos _)) (twins_planar hp he true)
          (u:=u.succ.succ) (v:=v.succ.succ) (by simpa [twins,parallelPath,incident] using he)
        refine ⟨⟨p.n',p.H,fun i => p.f i.succ.succ,
          p.inj.comp ((Fin.succ_injective _).comp (Fin.succ_injective _)), ?_, ?_, p.plane, ?_⟩,hp'⟩
        · intro i j h hne
          exact p.keep i.succ.succ j.succ.succ
            (by simpa [twins,parallelPath,incident] using h) (by simpa using hne)
        · intro i
          simp only [p.deg, Fin.succ_inj, twins_old]
          by_cases h : i=u ∨ i=v <;> simp [pairRow,Bool.toNat,h]
          omega
        · have hd := twins_new he true
          rw [p.extra, map_succ, map_succ]
          rw [show 2*(x+1+1)=2*(x+1)+2 by omega]
          simp only [Function.comp_apply,p.deg,hd.1,hd.2,Fin.succ_inj, Ne.symm (Fin.succ_ne_zero _),
            or_self,ite_false,Nat.add_zero,extrasD,Multiset.replicate_succ 3,Multiset.cons_add,Multiset.add_cons]
          rfl

end ExactStrip

/-- Pay the prescribed load on a single edge using cubic pairs,
fours, paired fives and additional twos. -/
theorem exactPatch {n : ℕ} {G : Graph n} {u v : Fin n}
    (hp : G.Planar) (he : G.adj u v=true)
    (x b y t : ℕ) (ok : b+y=0 ∨ 0<x) :
    Nonempty (Patch G u v (2*x+b+2*y+t) (extrasD (2*x) b (2*y) (t+y))) := by
  obtain ⟨p,_⟩ := ExactStrip.mixed hp he x b y t ok
  exact ⟨p⟩

end HalfBound

