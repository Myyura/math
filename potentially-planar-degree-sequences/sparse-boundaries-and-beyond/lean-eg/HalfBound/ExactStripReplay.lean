import HalfBound.ExactStrip
import HalfBound.ExactStackRuntime
import SparseBoundary.GraphContractionLayer7
import SparseBoundary.FanCone

/-!
# Kernel-checked semantics for weighted triangle insertions

A zero weight removes an edge and a positive weight records how many
copies are needed. The first copy is the edge itself, and the others are
internally disjoint paths of length two. Stack on the unweighted support
first and process all weights afterwards, including deleted edges.
-/
namespace HalfBound.StackCert
open SparseBoundary SparseBoundary.Graph
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-! A deferred weighted edge can be implemented in any bigger planar host
which still contains that edge. The degree equation uses an addition on
both sides so the zero-weight case does not depend on subtraction. -/

private structure Adjust {n : ℕ} (G : Graph n) (u v : Fin n) (w : ℕ) where
  n' : ℕ
  H : Graph n'
  f : Fin n → Fin n'
  inj : Function.Injective f
  keep : ∀ i j, G.adj i j = true →
    ¬ ((i=u ∧ j=v) ∨ (i=v ∧ j=u)) → H.adj (f i) (f j) = true
  deg : ∀ i, H.degree (f i) + (if i=u ∨ i=v then 1 else 0) =
    G.degree i + (if i=u ∨ i=v then w else 0)
  plane : H.Planar
  extra : Finset.univ.val.map H.degree =
    Finset.univ.val.map (H.degree ∘ f) + Multiset.replicate (w-1) 2

variable {n N : ℕ} {G : Graph n} {K : Graph N}
variable {d : Fin n → ℕ} {a : Fin n → Fin n → Prop} {m : Multiset ℕ}

private theorem adjust (hp : G.Planar) {u v : Fin n} (he : G.adj u v=true)
    (w : ℕ) : Nonempty (Adjust G u v w) := by
  cases w with
  | zero =>
    have plane : (G.eraseEdge u v).Planar :=
      planar_subgraph_map hp id (by exact fun _ _ e => e)
        (by intro i j h; rw [erase_adj,eraseRel,Bool.and_eq_true] at h; exact h.1)
    refine ⟨⟨n,G.eraseEdge u v,id,Function.injective_id,?_,?_,plane,by simp⟩⟩
    · intro i j e ne; simp [erase_adj,eraseRel,e]; grind
    · intro i
      have same := subdivide_old_degree he i
      rw [subdivide,degree_adjoin_succ] at same
      simpa [pairRow,Bool.toNat] using same
  | succ t =>
    obtain ⟨p⟩ := exactPatch hp he 0 0 0 t (Or.inl rfl)
    refine ⟨⟨p.n',p.H,p.f,p.inj,p.keep,?_,p.plane,?_⟩⟩
    · intro i; rw [p.deg]; split <;> omega
    · simpa [extrasD] using p.extra

private def Real (t : Multiset ℕ) := ∀ l : List ℕ, (l : Multiset ℕ) = t → Planaric l

private theorem real_of {l : List ℕ} (h : Planaric l) (e : (l : Multiset ℕ) = m) :
    Real m := by
  intro d hd
  exact (planaric_perm (Multiset.coe_eq_coe.mp (hd.trans e.symm))).mpr h

private theorem residual {f : Fin n → Fin N} (inj : Function.Injective f) :
    ∃ X : Multiset (Fin N), Finset.univ.val = Finset.univ.val.map f + X := by
  apply exists_add_of_le
  apply (Multiset.le_iff_subset (Multiset.Nodup.map inj Finset.univ.nodup)).mpr
  intro x _
  simp

private theorem fresh_of {f : Fin n → Fin N} {X : Multiset (Fin N)}
    (cover : Finset.univ.val = Finset.univ.val.map f + X) (y) (hy : y ∈ X) (i : Fin n) :
    y ≠ f i := by
  rintro rfl
  have nd : (Finset.univ.val.map f + X).Nodup := cover ▸ Finset.univ.nodup
  apply Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2 _ hy
  exact Multiset.mem_map_of_mem f (by simp)

private theorem cover_after {f : Fin n → Fin N} {X : Multiset (Fin N)}
    (cover : Finset.univ.val = Finset.univ.val.map f + X)
    {u v : Fin n} {h : ℕ}
    (p : Adjust K (f u) (f v) h) :
    ∃ Y : Multiset (Fin p.n'),
      Finset.univ.val = Finset.univ.val.map (p.f ∘ f) + Y ∧
      Y.map p.H.degree = X.map K.degree + Multiset.replicate (h-1) 2 := by
  obtain ⟨Z, hz⟩ := residual p.inj
  have z : Z.map p.H.degree = Multiset.replicate (h-1) 2 := by
    have eq := p.extra
    rw [hz, Multiset.map_add,Multiset.map_map] at eq
    exact add_left_cancel eq
  refine ⟨X.map p.f + Z, ?_, ?_⟩
  · rw [hz,cover,Multiset.map_add,Multiset.map_map,add_assoc]
  · rw [Multiset.map_add, Multiset.map_map,z]
    congr 1
    apply Multiset.map_congr rfl
    intro y hy
    have e := p.deg y
    simpa [fresh_of cover y hy] using e

private def Meets (G : Graph n) (d : Fin n → ℕ)
    (a : Fin n → Fin n → Prop) (m : Multiset ℕ) :=
  ∀ {N : ℕ} (K : Graph N) (_ : K.Planar) (f : Fin n → Fin N) (_ : Function.Injective f)
    (_ : ∀ i j, G.adj i j = true → ¬ a i j → K.adj (f i) (f j) = true)
    (X : Multiset (Fin N)) (_ : Finset.univ.val = Finset.univ.val.map f + X),
    Real (Finset.univ.val.map (fun i => K.degree (f i) + d i - G.degree i) +
       X.map K.degree + m)

private theorem startOK : Meets G G.degree (fun _ _ => True) 0 := by
  intro N K hp f _ _ X cover
  apply real_of (planaric_profile hp)
  simp only [Nat.add_sub_cancel,add_zero]
  have all : (↑(List.ofFn K.degree) : Multiset ℕ) = Finset.univ.val.map K.degree := by simp
  rw [all,cover,Multiset.map_add, Multiset.map_map]
  rfl

private theorem addOK (row : Fin n → Bool) (ih : Meets G d a m) :
    Meets (adjoinRow row G)
      (Fin.cases ((adjoinRow row G).degree 0) (fun x => d x + (row x).toNat)) (fresh a) m := by
  intro N K hp f inj keep X cover
  have cover' : Finset.univ.val = Finset.univ.val.map (f ∘ Fin.succ) + (f 0 ::ₘ X) := by
    rw [cover, Fin.univ_succ]
    simp [Function.comp_def]
    exact Multiset.cons_add _ (↑(List.ofFn (fun x : Fin n => f x.succ)) : Multiset (Fin N)) X
  have keep' : ∀ i j, G.adj i j=true → ¬ a i j → K.adj (f i.succ) (f j.succ)=true := by
    intro i j h na
    exact keep i.succ j.succ (by simpa [incident] using h) na
  have h := ih K hp _ (inj.comp (Fin.succ_injective _)) keep' _ cover'
  rw [map_succ]
  have eq (i : Fin n) : K.degree (f i.succ) + (d i + (row i).toNat) -
        (G.degree i + (row i).toNat) = K.degree (f i.succ) + d i - G.degree i := by omega
  simp only [eq,Nat.add_sub_cancel,Function.comp_def,Fin.cases_zero, Fin.cases_succ, degree_adjoin_succ,
    Multiset.map_cons,Multiset.add_cons,
    Multiset.cons_add] at h ⊢
  exact h


private def weighted (d w : ℕ) : ℕ := d+w-1

private theorem payOK {u v : Fin n}
    (edge : G.adj u v = true) (op : a u v) (op' : a v u)
    (du : 0 < d u) (dv : 0 < d v) (w : ℕ) (ih : Meets G d a m) :
    Meets G (fun x => if x=u ∨ x=v then weighted (d x) w else d x)
      (spare a u v) (m + Multiset.replicate (w-1) 2) := by
  intro N K hp f inj keep X cover
  have e := keep u v edge (fun h => h.2 (.inl ⟨rfl,rfl⟩))
  obtain ⟨p⟩ := adjust hp e w
  obtain ⟨Y, cover', more⟩ := cover_after cover p
  have keep' : ∀ i j, G.adj i j=true → ¬ a i j →
      p.H.adj ((p.f ∘ f) i) ((p.f ∘ f) j)=true := by
    intro i j h na
    apply p.keep _ _ (keep i j h (fun hs => na hs.1))
    simp only [inj.eq_iff]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact na op
    · exact na op'
  have recd := ih p.H p.plane _ (p.inj.comp inj) keep' _ cover'
  rw [more] at recd
  have fin : (fun i => p.H.degree ((p.f ∘ f) i) + d i - G.degree i) =
      (fun i => K.degree (f i) + (if i=u ∨ i=v then weighted (d i) w else d i) - G.degree i) := by
    funext i
    have ds := p.deg (f i)
    simp only [inj.eq_iff] at ds
    simp only [Function.comp_apply, weighted]
    split
    · rename_i yes
      have di : 0<d i := by rcases yes with rfl|rfl <;> assumption
      simp only [yes,ite_true] at ds
      omega
    · rename_i no
      simp only [no,ite_false] at ds
      omega
  rw [fin] at recd
  convert recd using 1
  ac_rfl

private structure Reserved (n : ℕ) where
  G : Graph n
  plane : G.Planar
  d : Fin n → ℕ
  free : Fin n → Fin n → Prop
  symm : ∀ x y, free x y → free y x
  more : Multiset ℕ
  cert : Meets G d free more

private def Reserved.start (G : Graph n) (hp : G.Planar) : Reserved n :=
  ⟨G,hp,G.degree,fun _ _ => True,fun _ _ => id,0,startOK⟩

private def Reserved.add (w : Reserved n) (row : Fin n → Bool)
    (h : (adjoinRow row w.G).Planar) : Reserved (n+1) :=
  ⟨_,h,_,_,by
    intro i j
    refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
    · exact id
    · exact id
    · exact id
    · exact w.symm x y,_,addOK row w.cert⟩

private def Reserved.pay (w : Reserved n) {u v : Fin n} (edge : w.G.adj u v = true)
    (f : w.free u v) (du : 0 < w.d u) (dv : 0 < w.d v) (q : ℕ) : Reserved n :=
  ⟨w.G,w.plane,_,_,by
    intro x y h
    exact ⟨w.symm _ _ h.1,by have := h.2; grind⟩,_,
    payOK edge f (w.symm _ _ f) du dv q w.cert⟩

private theorem Reserved.planar (r : Reserved n) : Real (Finset.univ.val.map r.d+r.more) := by
  have h := r.cert r.G r.plane id Function.injective_id (fun _ _ hh _ => hh) 0 (by simp)
  have eq : (fun i => r.G.degree (id i) + r.d i - r.G.degree i) = r.d := by
    funext i; simp
  rw [eq,Multiset.map_zero,add_zero] at h
  exact h

private def Live (a b c : ℕ) (i j k : Bool) (m : Multiset ℕ) : Prop :=
  ∃ (n : ℕ) (w : Reserved n) (x y z : Fin n),
    w.G.adj x y = true ∧ w.G.adj x z = true ∧ w.G.adj y z = true ∧
    (adjoinRow (triple x y z) w.G).Planar ∧
    (i = true → w.free x y) ∧ (j = true → w.free x z) ∧ (k = true → w.free y z) ∧
    w.d x = a ∧ w.d y = b ∧ w.d z = c ∧
    ∀ F : Fin n → ℕ, (∀ u, u≠x → u≠y → u≠z → F u = w.d u) →
      Finset.univ.val.map F + w.more = F x ::ₘ F y ::ₘ F z ::ₘ m

private theorem decomp (g : Fin (n+1) → ℕ) :
    Finset.univ.val.map g = g 0 ::ₘ Finset.univ.val.map (g ∘ Fin.succ) := by
  rw [Fin.univ_succ]
  simp [Function.comp_def]

private theorem begin_live : Live 2 2 2 true true true 0 := by
  let w := Reserved.start _ (Fan.square_cone_planar 2)
  refine ⟨3,w,0,1,2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · decide +revert
  · apply stack_planar w.plane
    · decide +revert
    · decide +revert
    · decide +revert
    · exact ⟨2,by decide +revert⟩
  · exact fun _ => trivial
  · exact fun _ => trivial
  · exact fun _ => trivial
  · decide +revert
  · decide +revert
  · decide +revert
  · intro F _
    rw [decomp,decomp,decomp]
    simp [w,Reserved.start]

variable {a b c : ℕ} {i j k : Bool} {m : Multiset ℕ}

private theorem Live.swapAB (l : Live a b c i j k m) :
    Live b a c i k j m := by
  obtain ⟨n,w,x,y,z,xy,xz,yz,st,fi,fj,fk,dx,dy,dz,ms⟩ := l
  refine ⟨n,w,y,x,z,(w.G.adj_comm _ _).trans xy,yz,xz,?_,
    fun e => w.symm _ _ (fi e),fk,fj,dy,dx,dz,?_⟩
  · have eq : triple y x z = triple x y z := by
      funext u; simp [triple,pairRow,Bool.or_comm]
    rwa [eq]
  · intro F h
    rw [ms F (fun u X Y Z => h u Y X Z)]
    exact Multiset.cons_swap _ _ _

private theorem Live.rotate (l : Live a b c i j k m) :
    Live c a b j k i m := by
  obtain ⟨n,w,x,y,z,xy,xz,yz,st,fi,fj,fk,dx,dy,dz,ms⟩ := l
  refine ⟨n,w,z,x,y,(w.G.adj_comm _ _).trans xz,(w.G.adj_comm _ _).trans yz,xy,?_,
    fun e => w.symm _ _ (fj e),fun e => w.symm _ _ (fk e),fi,dz,dx,dy,?_⟩
  · have eq : triple z x y = triple x y z := by
      funext u; simp [triple,pairRow,Bool.or_comm,Bool.or_left_comm]
    rwa [eq]
  · intro F h
    rw [ms F (fun u X Y Z => h u Z X Y),Multiset.cons_swap (F y) (F z),
      Multiset.cons_swap (F x) (F z)]

private theorem Live.payAB (l : Live a b c true j k m)
    (q : ℕ) (pa : 0<a) (pb : 0<b) :
    Live (weighted a q) (weighted b q) c false j k (m+Multiset.replicate (q-1) 2) := by
  obtain ⟨n,w,x,y,z,xy,xz,yz,st,fi,fj,fk,dx,dy,dz,ms⟩ := l
  have X : z ≠ x := by rintro rfl; simp at xz
  have Y : z ≠ y := by rintro rfl; simp at yz
  let v := w.pay xy (fi rfl) (by omega) (by omega) q
  refine ⟨n,v,x,y,z,xy,xz,yz,st,by simp,?_,?_,?_,?_,?_,?_⟩
  · exact fun e => ⟨fj e,by simp [X,Y]⟩
  · exact fun e => ⟨fk e,by simp [X,Y]⟩
  · simp [v,Reserved.pay,dx]
  · simp [v,Reserved.pay,dy]
  · simp [v,Reserved.pay,dz,X,Y]
  · intro F h
    have hh (u) (X : u≠x) (Y : u≠y) (Z : u≠z) : F u=w.d u := by
      simpa [v,Reserved.pay,X,Y] using h u X Y Z
    change _ + (w.more + Multiset.replicate (q-1) 2) = _
    rw [← add_assoc, ms F hh]
    simp only [Multiset.cons_add]

private theorem Live.payAC (l : Live a b c i true k m)
    (q : ℕ) (pa : 0<a) (pc : 0<c) :
    Live (weighted a q) b (weighted c q) i false k (m+Multiset.replicate (q-1) 2) :=
  (l.rotate.payAB q pc pa).rotate.rotate

private theorem Live.payBC (l : Live a b c i j true m)
    (q : ℕ) (pb : 0<b) (pc : 0<c) :
    Live a (weighted b q) (weighted c q) i j false (m+Multiset.replicate (q-1) 2) :=
  (l.swapAB.payAC q pb pc).swapAB

/-- Grow the triangle and optionally reserve a payment on the edge from
the retiring vertex to the new vertex. -/
private theorem Live.cross (l : Live a b c i j k m)
    (q : ℕ) :
    Live (b+1) (c+1) (2+q) k true true
      ((a+q)::ₘ(m+Multiset.replicate (q-1) 2)) := by
  obtain ⟨n,w,x,y,z,xy,xz,yz,st,_,_,fk,dx,dy,dz,ms⟩ := l
  have Y : y ≠ x := by rintro rfl; simp at xy
  have Z : z ≠ x := by rintro rfl; simp at xz
  let v := w.add (triple x y z) st
  have u : v.G.adj x.succ 0 = true := by simp [v, Reserved.add, incident, triple, pairRow]
  have r : v.G.adj y.succ z.succ = true := by simp [v, Reserved.add, incident, yz]
  have s : v.G.adj y.succ 0 = true := by simp [v, Reserved.add, incident, triple, pairRow]
  have t : v.G.adj z.succ 0 = true := by simp [v, Reserved.add, incident, triple, pairRow]
  let h := v.pay u (by simp [v,Reserved.add,fresh]) (by simp [v,Reserved.add,triple,pairRow])
    (by simp [v,Reserved.add,stack_new xy xz yz]) q
  refine ⟨n+1,h,y.succ,z.succ,0,r,s,t,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply stack_planar st r s t
    refine ⟨x.succ, ?_⟩
    intro p
    refine Fin.cases ?_ (fun i => ?_) p
    · simp
    · simp [incident,triple,pairRow]; grind
  · intro e
    exact ⟨fk e,by simp⟩
  · exact fun _ => ⟨by trivial, by simp [Y]⟩
  · exact fun _ => ⟨by trivial, by simp [Z]⟩
  · simp [h,v,Reserved.pay,Reserved.add,dy,Y,triple,pairRow]
  · simp [h,v,Reserved.pay,Reserved.add,dz,Z,triple,pairRow]
  · simp [h,v,Reserved.pay,Reserved.add,stack_new xy xz yz,weighted]
  · intro F pres
    have old (i) (X : i≠x) (Y : i≠y) (Z : i≠z) : (F ∘ Fin.succ) i = w.d i := by
      have e := pres i.succ (by simp [Y]) (by simp [Z]) (Fin.succ_ne_zero _)
      simpa [h,v,Reserved.pay,Reserved.add,triple,pairRow,X,Y,Z,beq_eq_false_iff_ne.mpr X,
        beq_eq_false_iff_ne.mpr Y, beq_eq_false_iff_ne.mpr Z] using e
    have stop : F x.succ = a+q := by
      have e := pres x.succ (by simp [Y.symm]) (by simp [Z.symm]) (Fin.succ_ne_zero _)
      simp [h,v,Reserved.pay,Reserved.add,triple,pairRow,dx,weighted] at e
      omega
    change _ + (w.more + Multiset.replicate (q-1) 2) = _
    rw [decomp,Multiset.cons_add,← add_assoc,ms _ old]
    simp only [Function.comp_apply,Multiset.cons_add,stop]
    rw [Multiset.cons_swap (a+q) (F y.succ),Multiset.cons_swap (a+q) (F z.succ),
        Multiset.cons_swap (F 0) (F y.succ),Multiset.cons_swap (F 0) (F z.succ)]

private def Correct (s : State) :=
  Live s.a s.b s.c false false false ((s.tail : Multiset ℕ) + Multiset.replicate s.cost 2)

private theorem initial_correct (q : Code) : Correct q.initial := by
  have e1 := begin_live.payAB q.ab (by decide) (by decide)
  have e2 := e1.payAC q.ac (by unfold weighted; omega) (by decide)
  have e3 := e2.payBC q.bc (by unfold weighted; omega) (by unfold weighted; omega)
  simp only [Correct,Code.initial,Multiset.replicate_add,Multiset.coe_nil]
  convert e3 using 1 <;> first | unfold weighted; omega | ac_rfl

private theorem order_correct {s : State} (ok : Correct s) (p : ℕ) :
    Live (s.order p).1 (s.order p).2.1 (s.order p).2.2 false false false
      ((s.tail : Multiset ℕ) + Multiset.replicate s.cost 2) := by
  unfold Correct at ok
  match p with
  | 0 => exact ok
  | 1 => exact ok.swapAB
  | 2 => exact ok.rotate
  | 3 => exact ok.swapAB.rotate
  | 4 => exact ok.rotate.rotate
  | _+5 => exact ok.rotate.swapAB

private theorem cast_cons (x : ℕ) (l : List ℕ) :
    ((x::l : List ℕ) : Multiset ℕ) = x ::ₘ (l : Multiset ℕ) := rfl

private theorem step_correct {s : State} (ok : Correct s) (e : ℕ × ℕ × ℕ × ℕ) :
    Correct (step s e) := by
  obtain ⟨p,x,y,z⟩ := e
  have h := order_correct ok p
  have h1 := (h.cross x).payAC y (by omega) (by omega)
  have h2 := h1.payBC z (by omega) (by unfold weighted; omega)
  simp only [Correct,step,cast_cons,Multiset.cons_add,Multiset.replicate_add] at h2 ⊢
  have pay (d w : ℕ) : weighted (d+1) w = d+w := by unfold weighted; omega
  have tip : weighted (weighted (2+x) y) z = x+y+z := by unfold weighted; omega
  rw [pay,pay,tip] at h2
  simpa only [add_assoc] using h2

private theorem run_correct {s : State} (ok : Correct s)
    (e : List (ℕ × ℕ × ℕ × ℕ)) : Correct (e.foldl step s) := by
  induction e generalizing s with
  | nil => exact ok
  | cons a rest ih => exact ih (step_correct ok a)

/-- The complete weighted insertion record has a simple planar realization
with exactly the number of extra twos charged by the checker. -/
theorem replay (q : Code) :
    Planaric (q.result.degrees ++ List.replicate q.result.cost 2) := by
  have ok : Correct q.result := run_correct (initial_correct q) q.steps
  obtain ⟨n,w,x,y,z,_,_,_,_,_,_,_,dx,dy,dz,all⟩ := ok
  apply w.planar
  rw [all _ (fun _ _ _ _ => rfl),dx,dy,dz]
  simp only [State.degrees,← Multiset.coe_add,cast_cons,Multiset.coe_replicate,
    Multiset.cons_add]

/-- A successful check gives the required upper bound for the target
list. There is no assumption about the method used to discover the code. -/
theorem sound {h : List ℕ} {c : Code} (ok : verify h c = true) :
    ∃ t ≤ (h.length-4)/2, Planaric (h ++ List.replicate t 2) := by
  simp only [verify,Bool.and_eq_true] at ok
  obtain ⟨cost,perm⟩ := ok
  exact ⟨c.result.cost, of_decide_eq_true cost,
    (planaric_perm ((List.isPerm_iff.mp perm).append_right _)).mp (replay c)⟩

end HalfBound.StackCert

