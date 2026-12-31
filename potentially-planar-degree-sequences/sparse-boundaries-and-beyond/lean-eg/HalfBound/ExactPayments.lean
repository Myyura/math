import HalfBound.ChainPatch
import HalfBound.ExactPacking
import HalfBound.ExactTrace
import HalfBound.Patch
import SparseBoundary.FanCone

import HalfBound.ExactPay
import HalfBound.ExactStrip
import HalfBound.Assembly

/-! Each paid unit is attached to a distinct edge of a rolling triangle.
Free fours are inserted in a pair of faces before the edge is paid.
The resulting certificates are evaluated in reverse order, just as in
ExactRealize. -/
namespace HalfBound
open SparseBoundary SparseBoundary.Graph

def GlueLaw : Prop :=
  ∀ {k a b c t : ℕ},
    (∀ {n : ℕ} {G : Graph n} {u v : Fin n}, G.Planar → G.adj u v = true →
       Nonempty (Patch G u v k (extrasD a b c t))) →
    ∀ {n : ℕ} {G : Graph n} {u v : Fin n}, G.Planar → G.adj u v = true →
       Nonempty (Patch G u v (4+k) (extrasD a b (10+c) t))

theorem Coin.graph {k a b c t} (q : Coin k a b c t) (glue : GlueLaw) :
    ∀ {n : ℕ} {G : Graph n} {u v : Fin n}, G.Planar → G.adj u v = true →
       Nonempty (Patch G u v k (extrasD a b c t)) := by
  induction q with
  | mixed x b y t ok => exact fun hp e => exactPatch hp e _ _ _ _ ok
  | single x t =>
    intro n G u v hp e
    have h := patch hp e ⟨0,x,true,0,t⟩ true
    simpa [Pay.units,Pay.threes,Pay.extra,extrasD,Nat.mul_add] using h
  | fours b t pos =>
    intro n G u v hp e
    have h := patch hp e ⟨b,0,false,0,t⟩ true
    simpa [Pay.units,Pay.threes,Pay.extra,extrasD,show b≠0 by omega,
      show t+2=2+t by omega] using h
  | ico _ ih => exact glue ih
  | chain a b j t del non => exact fun hp e => Strict.chain_patch hp e a b j t del non

inductive AllPay : Slots → ℕ → ℕ → ℕ → ℕ → Prop
  | nil : AllPay [] 0 0 0 0
  | cons {k a b c t A B C T : ℕ} {s : Slots} {flag : Bool} {f : ℕ}
      (may : flag=true → f=0) (one : Coin k a b c t) (rest : AllPay s A B C T) :
      AllPay ((flag,f+k)::s) (a+A) (f+b+B) (c+C) (t+T)

namespace Whole
structure Order where
  k : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  t : ℕ

def Order.valid (q : Order) := Coin q.k q.a q.b q.c q.t
def Order.rest (q : Order) (_ : Bool) := extrasD q.a q.b q.c q.t
def Order.gain (q : Order) (_ : Bool) := q.k

inductive Commit : {n : ℕ} → Graph n → (Fin n → ℕ) → (Fin n → Fin n → Prop) → Multiset ℕ → Prop
  | start {n} (G : Graph n) : Commit G G.degree (fun _ _ => True) 0
  | add {n} {G : Graph n} {d f m} (r : Commit G d f m) (row : Fin n → Bool) :
    Commit (adjoinRow row G)
      (Fin.cases ((adjoinRow row G).degree 0) (fun x => d x + (row x).toNat)) (fresh f) m
  | pay {n} {G : Graph n} {d f m} (r : Commit G d f m) {u v : Fin n}
      (edge : G.adj u v = true) (openEdge : f u v) (q : Order) (ok : q.valid) (flag : Bool) :
    Commit G (fun x => d x + (if x=u ∨ x=v then q.gain flag else 0))
      (spare f u v) (m + q.rest flag)

structure Reserved (n : ℕ) where
  G : Graph n
  plane : G.Planar
  d : Fin n → ℕ
  free : Fin n → Fin n → Prop
  symm : ∀ x y, free x y → free y x
  more : Multiset ℕ
  cert : Commit G d free more

variable {n : ℕ}

def Reserved.start (G : Graph n) (hp : G.Planar) : Reserved n :=
  ⟨G,hp,G.degree,fun _ _ => True,fun _ _ => id,0,.start G⟩

def Reserved.add (w : Reserved n) (row : Fin n → Bool) (h : (adjoinRow row w.G).Planar) : Reserved (n+1) :=
  ⟨_,h,_,_,by
    intro i j
    refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
    · exact id
    · exact id
    · exact id
    · exact w.symm x y,_,.add w.cert row⟩

def Reserved.pay (w : Reserved n) {u v : Fin n} (edge : w.G.adj u v = true) (f : w.free u v)
    (q : Order) (ok : q.valid) (flag : Bool) : Reserved n :=
  ⟨w.G,w.plane,_,_,by
    intro x y h
    exact ⟨w.symm _ _ h.1,by have := h.2; grind⟩,_,.pay w.cert edge f q ok flag⟩

def Receipt (t : Multiset ℕ) := ∃ n, ∃ w : Reserved n, Finset.univ.val.map w.d + w.more = t
namespace Realize
variable {n N : ℕ} {G : Graph n} {K : Graph N}
variable {d : Fin n → ℕ} {a : Fin n → Fin n → Prop} {m : Multiset ℕ}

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

private theorem dominates (r : Commit G d a m) : ∀ i, G.degree i ≤ d i := by
  induction r with
  | start => exact fun _ => le_rfl
  | add _ _ ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_rfl
    · simp only [Fin.cases_succ,degree_adjoin_succ]
      exact Nat.add_le_add_right (ih j) _
  | pay _ _ _ _ _ _ ih => exact fun j => le_trans (ih j) (Nat.le_add_right ..)

private theorem cover_after {f : Fin n → Fin N} {X : Multiset (Fin N)}
    (cover : Finset.univ.val = Finset.univ.val.map f + X)
    {u v : Fin n} {h : ℕ} {D : Multiset ℕ}
    (p : Patch K (f u) (f v) h D) :
    ∃ Y : Multiset (Fin p.n'),
      Finset.univ.val = Finset.univ.val.map (p.f ∘ f) + Y ∧
      Y.map p.H.degree = X.map K.degree + D := by
  obtain ⟨Z, hz⟩ := residual p.inj
  have z : Z.map p.H.degree = D := by
    have eq := p.extra
    rw [hz, Multiset.map_add,Multiset.map_map] at eq
    exact add_left_cancel eq
  refine ⟨X.map p.f + Z, ?_, ?_⟩
  · rw [hz,cover,Multiset.map_add,Multiset.map_map,add_assoc]
  · rw [Multiset.map_add, Multiset.map_map,z]
    congr 1
    apply Multiset.map_congr rfl
    intro y hy
    simp [p.deg,fresh_of cover y hy]

private def Meets (G : Graph n) (d : Fin n → ℕ)
    (a : Fin n → Fin n → Prop) (m : Multiset ℕ) :=
  ∀ {N : ℕ} (K : Graph N) (_ : K.Planar) (f : Fin n → Fin N) (_ : Function.Injective f)
    (_ : ∀ i j, G.adj i j = true → ¬ a i j → K.adj (f i) (f j) = true)
    (X : Multiset (Fin N)) (_ : Finset.univ.val = Finset.univ.val.map f + X),
    Real (Finset.univ.val.map (fun i => K.degree (f i) + (d i - G.degree i)) +
       X.map K.degree + m)

private theorem startOK : Meets G G.degree (fun _ _ => True) 0 := by
  intro N K hp f _ _ X cover
  apply real_of (planaric_profile hp)
  simp only [Nat.sub_self,add_zero]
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
  simp only [Function.comp_def,Fin.cases_zero, Fin.cases_succ, degree_adjoin_succ,
    Nat.add_sub_add_right,Nat.sub_self,Nat.add_zero,Multiset.map_cons,Multiset.add_cons,
    Multiset.cons_add] at h ⊢
  exact h

private theorem rsymm (r : Commit G d a m) : ∀ i j, a i j → a j i := by
  induction r with
  | start => exact fun _ _ => id
  | add _ _ ih =>
    intro i j
    refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
    · exact id
    · exact id
    · exact id
    · exact ih x y
  | pay _ _ _ _ _ _ ih =>
    intro i j h
    exact ⟨ih i j h.1,by have := h.2; grind⟩

private theorem payOK (seeds : GlueLaw) (r : Commit G d a m) {u v : Fin n}
    (edge : G.adj u v = true) (openEdge : a u v) (q : Order) (ok : q.valid) (flag : Bool)
    (ih : Meets G d a m) :
    Meets G (fun x => d x + (if x=u ∨ x=v then q.gain flag else 0))
      (spare a u v) (m + q.rest flag) := by
  intro N K hp f inj keep X cover
  have ne : u ≠ v := by rintro rfl; simp at edge
  have e := keep u v edge (fun h => h.2 (.inl ⟨rfl,rfl⟩))
  obtain ⟨p⟩ : Nonempty (Patch K (f u) (f v) (q.gain flag) (q.rest flag)) :=
    Coin.graph ok seeds hp e
  obtain ⟨Y, cover', more⟩ := cover_after cover p
  have keep' : ∀ i j, G.adj i j=true → ¬ a i j →
      p.H.adj ((p.f ∘ f) i) ((p.f ∘ f) j)=true := by
    intro i j h na
    apply p.keep _ _ (keep i j h (fun hs => na hs.1))
    simp only [inj.eq_iff]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact na openEdge
    · exact na (rsymm r _ _ openEdge)
  have recd := ih p.H p.plane _ (p.inj.comp inj) keep' _ cover'
  rw [more] at recd
  let D := fun i => p.H.degree ((p.f ∘ f) i) + (d i - G.degree i)
  have fin : D = (fun i => K.degree (f i) +
        (d i + (if i=u ∨ i=v then q.gain flag else 0) - G.degree i)) := by
    funext i
    simp only [D,Function.comp_apply,p.deg,inj.eq_iff]
    have := dominates r i
    split <;> omega
  change Real (Finset.univ.val.map D + (X.map K.degree + q.rest flag) + m) at recd
  rw [fin] at recd
  convert recd using 1
  ac_rfl

private theorem meets (seeds : GlueLaw) (r : Commit G d a m) : Meets G d a m := by
  induction r with
  | start => exact startOK
  | add _ row ih => exact addOK row ih
  | pay r edge op q ok flag ih => exact payOK seeds r edge op q ok flag ih

end Realize
open Realize

theorem Receipt.planar {m : Multiset ℕ} (w : Receipt m)
    (cone : GlueLaw)
    (d : List ℕ) (eq : (d : Multiset ℕ) = m) : Planaric d := by
  obtain ⟨n,D,e⟩ := w
  have h := meets cone D.cert D.G D.plane id Function.injective_id (fun _ _ hh _ => hh)
    0 (by simp)
  have fin : (fun i => D.G.degree (id i) + (D.d i - D.G.degree i)) = D.d := by
    funext i
    exact Nat.add_sub_of_le (dominates D.cert i)
  rw [fin,Multiset.map_zero,add_zero,e] at h
  exact h d eq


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
    (q : Order) (ok : q.valid) (flag : Bool) :
    Live (a+q.gain flag) (b+q.gain flag) c false j k (m+q.rest flag) := by
  obtain ⟨n,w,x,y,z,xy,xz,yz,st,fi,fj,fk,dx,dy,dz,ms⟩ := l
  have X : z ≠ x := by rintro rfl; simp at xz
  have Y : z ≠ y := by rintro rfl; simp at yz
  let v := w.pay xy (fi rfl) q ok flag
  refine ⟨n,v,x,y,z,xy,xz,yz,st,by simp,?_,?_,?_,?_,?_,?_⟩
  · exact fun e => ⟨fj e,by simp [X,Y]⟩
  · exact fun e => ⟨fk e,by simp [X,Y]⟩
  · simp [v,Reserved.pay,dx]
  · simp [v,Reserved.pay,dy]
  · simp [v,Reserved.pay,dz,X,Y]
  · intro F h
    have hh (u) (X : u≠x) (Y : u≠y) (Z : u≠z) : F u=w.d u := by
      simpa [v,Reserved.pay,X,Y] using h u X Y Z
    change _ + (w.more + q.rest flag) = _
    rw [← add_assoc, ms F hh]
    simp only [Multiset.cons_add]

private theorem Live.payAC (l : Live a b c i true k m)
    (q : Order) (ok : q.valid) (flag : Bool) :
    Live (a+q.gain flag) b (c+q.gain flag) i false k (m+q.rest flag) :=
  (l.rotate.payAB q ok flag).rotate.rotate

private theorem Live.payBC (l : Live a b c i j true m)
    (q : Order) (ok : q.valid) (flag : Bool) :
    Live a (b+q.gain flag) (c+q.gain flag) i j false (m+q.rest flag) :=
  (l.swapAB.payAC q ok flag).swapAB

/-- Grow the triangle and optionally reserve a payment on the edge from
the retiring vertex to the new vertex. -/
private theorem Live.cross (l : Live a b c i j k m)
    (q : Order) (ok : q.valid) :
    Live (b+1) (c+1) (3+q.gain true) k true true
      ((a+1+q.gain true)::ₘ(m+q.rest true)) := by
  obtain ⟨n,w,x,y,z,xy,xz,yz,st,_,_,fk,dx,dy,dz,ms⟩ := l
  have Y : y ≠ x := by rintro rfl; simp at xy
  have Z : z ≠ x := by rintro rfl; simp at xz
  let v := w.add (triple x y z) st
  have u : v.G.adj x.succ 0 = true := by simp [v, Reserved.add, incident, triple, pairRow]
  have r : v.G.adj y.succ z.succ = true := by simp [v, Reserved.add, incident, yz]
  have s : v.G.adj y.succ 0 = true := by simp [v, Reserved.add, incident, triple, pairRow]
  have t : v.G.adj z.succ 0 = true := by simp [v, Reserved.add, incident, triple, pairRow]
  let h := v.pay u (by simp [v,Reserved.add,fresh]) q ok true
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
  · simp [h,v,Reserved.pay,Reserved.add,stack_new xy xz yz]
  · intro F pres
    have old (i) (X : i≠x) (Y : i≠y) (Z : i≠z) : (F ∘ Fin.succ) i = w.d i := by
      have e := pres i.succ (by simp [Y]) (by simp [Z]) (Fin.succ_ne_zero _)
      simpa [h,v,Reserved.pay,Reserved.add,triple,pairRow,X,Y,Z,beq_eq_false_iff_ne.mpr X,
        beq_eq_false_iff_ne.mpr Y, beq_eq_false_iff_ne.mpr Z] using e
    have stop : F x.succ = a+1+q.gain true := by
      have e := pres x.succ (by simp [Y.symm]) (by simp [Z.symm]) (Fin.succ_ne_zero _)
      simpa [h,v,Reserved.pay,Reserved.add,triple,pairRow,dx] using e
    change _ + (w.more + q.rest true) = _
    rw [decomp,Multiset.cons_add,← add_assoc,ms _ old]
    simp only [Function.comp_apply,Multiset.cons_add,stop]
    rw [Multiset.cons_swap (a+1+_) (F y.succ),Multiset.cons_swap (a+1+_) (F z.succ),
        Multiset.cons_swap (F 0) (F y.succ),Multiset.cons_swap (F 0) (F z.succ)]

private theorem Live.grow (l : Live a b c i j k m) :
    Live (b+1) (c+1) 3 k true true ((a+1)::ₘm) := by
  let zero : Order := ⟨0,0,0,0,0⟩
  have g : zero.gain true = 0 := rfl
  have r : zero.rest true = 0 := by simp [zero, Order.rest, extrasD]
  simpa only [g,r,add_zero] using l.cross zero (.mixed 0 0 0 0 (Or.inl rfl))

private theorem Live.run (l : Live a b 3 i true true m) (r : ℕ) :
    Live (a+r) (b+r) 3 i true true (m+Multiset.replicate r 4) := by
  induction r with
  | zero => simpa using l
  | succ r ih =>
    simpa only [Nat.add_succ, Multiset.replicate_succ,Multiset.add_cons] using ih.rotate.grow

theorem spend_head {s : Slots} {flag : Bool} {w A B C T : ℕ}
    (sp : AllPay ((flag,w)::s) A B C T) :
    ∃ (q : Order) (f A' B' C' T' : ℕ), q.valid ∧ AllPay s A' B' C' T' ∧
      (flag=true → f=0) ∧ f+q.gain true = w ∧
      ∀ t, ((t + extrasD A' B' C' T') + Multiset.replicate f 4) + q.rest true =
        t + extrasD A B C T := by
  cases sp with
  | @cons k a b c t A B C T _ _ f may one rest =>
    refine ⟨⟨k,a,b,c,t⟩,f,_,_,_,_,one,rest,may,rfl,?_⟩
    intro m
    simp [Order.rest,extrasD,Multiset.replicate_add, add_comm, add_left_comm, add_assoc]

theorem true_head {s : Slots} {w A B C T : ℕ}
    (sp : AllPay ((true,w)::s) A B C T) :
    ∃ (q : Order) (A' B' C' T' : ℕ), q.valid ∧ AllPay s A' B' C' T' ∧ q.gain true = w ∧
      ∀ t, (t + extrasD A' B' C' T') + q.rest true = t + extrasD A B C T := by
  obtain ⟨q,f,a,b,c,t,ok,r,may,e,h⟩ := spend_head sp
  specialize may rfl
  subst f
  exact ⟨q,a,b,c,t,ok,r,by simpa using e,by simpa using h⟩

private theorem live {t : Multiset ℕ} {s : Slots} {A B C T : ℕ}
    (tr : FlexTrace a b c i j k t s) (sp : AllPay s A B C T) :
    Live a b c i j k (t + extrasD A B C T) := by
  induction tr generalizing A B C T with
  | start =>
    cases sp
    simpa [extrasD] using begin_live
  | rotate _ ih => exact (ih sp).rotate
  | swap _ ih => exact (ih sp).swapAB
  | ab _ _ ih =>
    obtain ⟨q,_,_,_,_,ok,rest,rfl,eq⟩ := true_head sp
    have hyp := (ih rest).payAB q ok true
    simpa only [eq] using hyp
  | ac _ _ ih =>
    obtain ⟨q,_,_,_,_,ok,rest,rfl,eq⟩ := true_head sp
    have hyp := (ih rest).payAC q ok true
    simpa only [eq] using hyp
  | bc _ _ ih =>
    obtain ⟨q,_,_,_,_,ok,rest,rfl,eq⟩ := true_head sp
    have hyp := (ih rest).payBC q ok true
    simpa only [eq] using hyp
  | grow _ ih =>
    rw [Multiset.cons_add]
    exact (ih sp).grow
  | cross _ _ ih =>
    obtain ⟨q,_,_,_,_,ok,rest,rfl,eq⟩ := true_head sp
    have hyp := (ih rest).cross q ok
    rw [Multiset.cons_add]
    simpa only [eq] using hyp
  | strip _ _ ih =>
    obtain ⟨q,f,_,_,_,_,ok,rest,_,rfl,eq⟩ := spend_head sp
    rw [Multiset.cons_add]
    simpa only [Multiset.cons_add,eq,Nat.add_assoc] using
      ((ih rest).grow.run f).payAB q ok true

/-- The three active vertices and every retired degree appear exactly
once. The remaining vertices are precisely those counted by the plan. -/
theorem sound {t : Multiset ℕ} {s : Slots} {A B C T : ℕ}
    (tr : FlexTrace a b c i j k t s) (sp : AllPay s A B C T) :
    Receipt ((a::ₘb::ₘc::ₘt) + extrasD A B C T) := by
  obtain ⟨n,w,_,_,_,_,_,_,_,_,_,_,da,db,dc,h⟩ := live tr sp
  exact ⟨n,w,by rw [h _ (fun _ _ _ _ => rfl), da, db, dc]; simp only [Multiset.cons_add]⟩


end Whole

theorem Pack.paid {t s A B C T} (p : Pack t s) (glue : GlueLaw)
    (use : AllPay s A B C T) : MPlan (t + extrasD A B C T) := by
  obtain ⟨_,_,_,_,_,_,_,tr,rfl⟩ := p.flex
  exact ⟨_,Multiset.coe_toList _,(Whole.sound tr use).planar glue _ (Multiset.coe_toList _)⟩

theorem pair_paid {v A B C T : ℕ} (hv : 3 ≤ v) (glue : GlueLaw)
    (use : AllPay [(true,v-1)] A B C T) :
    MPlan ((v ::ₘ v ::ₘ 0) + extrasD A B C T) := by
  obtain ⟨q,_,_,_,_,ok,r,e,h⟩ := Whole.true_head use
  cases r
  let w := Whole.Reserved.start _ (Fan.square_cone_planar 1)
  have edge : w.G.adj 0 1 = true := by decide +revert
  let u := w.pay edge (by trivial) q ok true
  have deg : ∀ i, w.d i = 1 := by unfold w; decide
  have eq : ∀ i, u.d i = v := by
    intro i
    have a : i=0 ∨ i=1 := by exact (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i
    simp only [u, Whole.Reserved.pay,deg,a,ite_true]
    omega
  have done : Whole.Receipt ((v::ₘv::ₘ0)+extrasD A B C T) := by
    refine ⟨2,u,?_⟩
    rw [map_succ,map_succ]
    simp only [Function.comp_def,eq]
    change _ + (0 + q.rest true) = _
    rw [←h]
    simp [extrasD,Multiset.cons_add]
  exact ⟨_,Multiset.coe_toList _,done.planar glue _ (Multiset.coe_toList _)⟩

end HalfBound
