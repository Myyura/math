import HalfBound.Trace
import HalfBound.Stack
namespace HalfBound
open SparseBoundary Graph
def extrasD (a b c t : ℕ) : Multiset ℕ :=
  Multiset.replicate a 3 + Multiset.replicate b 4 + Multiset.replicate c 5 + Multiset.replicate t 2

def Pay.rest (q : Pay) (flag : Bool) := extrasD q.threes (if flag then q.four else 0) q.fives (q.twos flag)
def Pay.gain (q : Pay) (flag : Bool) := q.units flag - (if flag then 0 else q.four)

def spare {n : ℕ} (f : Fin n → Fin n → Prop) (a b : Fin n) (x y : Fin n) : Prop :=
 f x y ∧ ¬ ((x=a ∧ y=b) ∨ (x=b ∧ y=a))

def fresh {n : ℕ} (f : Fin n → Fin n → Prop) : Fin (n+1) → Fin (n+1) → Prop :=
 Fin.cases (fun _ => True) (fun x => Fin.cases True (f x))

inductive Reserve : {n : ℕ} → Graph n → (Fin n → ℕ) → (Fin n → Fin n → Prop) → Multiset ℕ → Prop
  | start {n} (G : Graph n) : Reserve G G.degree (fun _ _ => True) 0
  | add {n} {G : Graph n} {d f m} (r : Reserve G d f m) (row : Fin n → Bool) :
    Reserve (adjoinRow row G)
      (Fin.cases ((adjoinRow row G).degree 0) (fun x => d x + (row x).toNat)) (fresh f) m
  | pay {n} {G : Graph n} {d f m} (r : Reserve G d f m) {u v : Fin n}
      (edge : G.adj u v = true) (openEdge : f u v) (q : Pay) (ok : q.valid) (flag : Bool) :
    Reserve G (fun x => d x + (if x=u ∨ x=v then q.gain flag else 0))
      (spare f u v) (m + q.rest flag)

structure Delay (n : ℕ) where
  G : Graph n
  plane : G.Planar
  d : Fin n → ℕ
  free : Fin n → Fin n → Prop
  symm : ∀ x y, free x y → free y x
  more : Multiset ℕ
  cert : Reserve G d free more

variable {n : ℕ}

def Delay.start (G : Graph n) (hp : G.Planar) : Delay n :=
  ⟨G,hp,G.degree,fun _ _ => True,fun _ _ => id,0,.start G⟩

def Delay.add (w : Delay n) (row : Fin n → Bool) (h : (adjoinRow row w.G).Planar) : Delay (n+1) :=
  ⟨_,h,_,_,by
    intro i j
    refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
    · exact id
    · exact id
    · exact id
    · exact w.symm x y,_,.add w.cert row⟩

def Delay.pay (w : Delay n) {u v : Fin n} (edge : w.G.adj u v = true) (f : w.free u v)
    (q : Pay) (ok : q.valid) (flag : Bool) : Delay n :=
  ⟨w.G,w.plane,_,_,by
    intro x y h
    exact ⟨w.symm _ _ h.1,by have := h.2; grind⟩,_,.pay w.cert edge f q ok flag⟩

def Delivers (t : Multiset ℕ) := ∃ n, ∃ w : Delay n, Finset.univ.val.map w.d + w.more = t
end HalfBound
