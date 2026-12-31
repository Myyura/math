import RevisionDiskCycle
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Oriented triangular faces for the concentric-cycle disks. The same fold
enumerates faces (singleton weights), counts faces (unit weights), and
counts corners. No graph embedding or rotation predicates enter this file.
-/
namespace Recognition.RevisionDisk.Cycle
variable {b : ℕ} [NeZero b]
inductive V (b : ℕ)
| pole
| ring (k : ℕ) (i : ZMod b)
| tip (i : ZMod b)
deriving DecidableEq

open V
variable {M : Type} [AddCommMonoid M]
abbrev Weight (b : ℕ) (M : Type) := V b → V b → V b → M

def cell (f : Weight b M) (k : ℕ) (i : ZMod b) :=
  f (ring k i) (ring k (i+1)) (ring (k+1) i)

def splitCell (f : Weight b M) (i : ZMod b) :=
  f (ring 0 i) (ring 0 (i+1)) (tip i) +
  f (ring 0 (i+1)) (ring 1 i) (tip i) +
  f (ring 1 i) (ring 0 i) (tip i)

def rest (f : Weight b M) (k : ℕ) (i : ZMod b) :=
  f (ring k (i+1)) (ring (k+1) (i+1)) (ring (k+1) i)

def mesh (x : Bits b) (f : Weight b M) :=
  (∑ i : ZMod b, f (ring b i) (ring b (i+1)) pole) +
  (∑ k ∈ Finset.Ico 1 b, ∑ i : ZMod b, (cell f k i + rest f k i)) +
  ∑ i : ZMod b, ((if i ∈ x then splitCell f i else cell f 0 i) + rest f 0 i)

def faces (x : Bits b) := mesh x (fun a c d => ({(a,c,d)} : Multiset (V b × V b × V b)))

theorem fold_faces (x : Bits b) (f : Weight b M) :
    ((faces x).map (fun t => f t.1 t.2.1 t.2.2)).sum = mesh x f := by
  let h : Multiset (V b × V b × V b) →+ M :=
    ⟨⟨fun s => (s.map (fun t => f t.1 t.2.1 t.2.2)).sum,by simp⟩,by
      intro s t; simp⟩
  have e (u v w : V b) : h {(u,v,w)} = f u v w := by change (Multiset.map (fun t : V b × V b × V b => f t.1 t.2.1 t.2.2) {(u,v,w)}).sum = _; simp
  change h (faces x) = _
  simp only [faces,mesh,cell,rest,splitCell,map_sum,map_add,apply_ite h,e]

theorem expand (x : Bits b) (f : Weight b M) (g : ZMod b → M)
    (h : ∀ i, splitCell f i = cell f 0 i + g i) :
    mesh x f =
    (∑ i : ZMod b, f (ring b i) (ring b (i+1)) pole) +
    (∑ k ∈ Finset.range b, ∑ i : ZMod b, (cell f k i + rest f k i)) +
    ∑ i ∈ x, g i := by
  have hu : Finset.range b = insert 0 (Finset.Ico 1 b) := by
    ext n
    have := NeZero.ne b
    simp; omega
  have ext (i : ZMod b) :
      (if i ∈ x then splitCell f i else cell f 0 i) + rest f 0 i =
      (cell f 0 i + rest f 0 i) + if i ∈ x then g i else 0 := by
    by_cases hi : i ∈ x <;> simp [hi,h,add_right_comm]
  have a : (Finset.univ.filter (fun i => i ∈ x)) = x := by ext; simp
  simp only [mesh,hu,Finset.sum_insert (show 0 ∉ Finset.Ico 1 b by simp),ext]
  rw [Finset.sum_add_distrib (s:=Finset.univ) (g:=fun i => if i ∈ x then g i else 0),
      ←Finset.sum_filter, a]
  ac_rfl

def hit (z v : V b) : ℕ := if z=v then 1 else 0

def incidences (z : V b) : Weight b ℕ := fun u v w => hit z u + hit z v + hit z w

theorem corners (x : Bits b) (z : V b) :
    mesh x (incidences z) =
    (2*(∑ i : ZMod b, hit z (ring b i)) + b * hit z pole) +
    (∑ k ∈ Finset.range b, (3*(∑ i : ZMod b, hit z (ring k i)) +
       3*(∑ i : ZMod b, hit z (ring (k+1) i)))) +
    ((∑ i ∈ x, hit z (ring 0 i)) + (∑ i ∈ x, hit z (ring 0 (i+1))) +
      (∑ i ∈ x, hit z (ring 1 i)) + 3*(∑ i ∈ x, hit z (tip i))) := by
  rw [expand x _ (fun i => hit z (ring 0 i) + hit z (ring 0 (i+1)) +
    hit z (ring 1 i) + 3*hit z (tip i)) (by intro i; unfold splitCell cell incidences; ring)]
  have shift (k : ℕ) : (∑ i : ZMod b, hit z (ring k (i+1))) =
      ∑ i : ZMod b, hit z (ring k i) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)
  congr 1
  · congr 1
    · simp only [incidences,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        ZMod.card,smul_eq_mul,shift]; ring
    · apply Finset.sum_congr rfl
      intro k _
      simp only [cell,rest,incidences,Finset.sum_add_distrib,shift]; ring
  · simp only [Finset.sum_add_distrib,Finset.mul_sum]

theorem face_count (x : Bits b) : mesh x (fun _ _ _ => 1) = b + 2*b^2 + 2*x.card := by
  rw [expand x _ (fun _ => 2) (by intro i; rfl)]
  simp [cell,rest,ZMod.card]; ring

theorem ring_corners (x : Bits b) (n : ℕ) (i : ZMod b) :
    mesh x (incidences (ring n i)) =
    (if n=b then 2 else 0) + ((if n<b then 3 else 0) +
      (if 0<n ∧ n≤b then 3 else 0)) +
    ((if n=0 then bit x i + bit x (i-1) else 0) + (if n=1 then bit x i else 0)) := by
  have row (S : Bits b) (k : ℕ) :
      (∑ j ∈ S, hit (ring n i) (ring k j)) = if n=k then bit S i else 0 := by
    by_cases hn : n=k <;> simp [hn,bit,hit]
  have rot : (∑ j ∈ x, hit (ring n i) (ring 0 (j+1))) =
      if n=0 then bit x (i-1) else 0 := by
    by_cases hn : n=0 <;> simp [hn,bit,hit,←sub_eq_iff_eq_add]
  have bas : (∑ k ∈ Finset.range b, if n=k+1 then 3 else 0) =
      if 0<n ∧ n≤b then 3 else 0 := by
    cases n with
    | zero => simp
    | succ n => simp 
  rw [corners]
  simp only [row,rot,show bit (Finset.univ : Bits b) i = 1 by simp [bit],
    Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,bas]
  by_cases hn : n=0 <;> simp [hn,hit,Finset.sum_ite_eq] 

theorem pole_corners (x : Bits b) : mesh x (incidences pole) = b := by
  rw [corners]; simp [hit]

theorem tip_corners (x : Bits b) (i : ZMod b) (hi : i ∈ x) :
    mesh x (incidences (tip i)) = 3 := by
  rw [corners]; simp [hit,hi]

theorem rim_degree (hb : 5 ≤ b) (x : Bits b) (i : ZMod b) :
    mesh x (incidences (ring 0 i)) + 1 = deg x i := by
  rw [ring_corners]
  simp [deg, NeZero.ne' b, show 0 < b by omega]
  omega

def rowBag (x : Bits b) (k : ℕ) :=
  ∑ i : ZMod b, ({mesh x (incidences (ring k i))} : Multiset ℕ)

def inside (x : Bits b) : Multiset ℕ :=
  {mesh x (incidences pole)} + rowBag x 1 +
  (∑ k ∈ Finset.Ico 2 b, rowBag x k) + rowBag x b +
  ∑ i ∈ x, ({mesh x (incidences (tip i))} : Multiset ℕ)

def profile (b h : ℕ) : Multiset ℕ :=
  {b} + (h • ({7} : Multiset ℕ) + (b-h) • ({6} : Multiset ℕ)) +
  (b-2) • (b • ({6} : Multiset ℕ)) + b • ({5} : Multiset ℕ) + h • ({3} : Multiset ℕ)

theorem inside_eq (hb : 5 ≤ b) (x : Bits b) : inside x = profile b x.card := by
  have fst (i : ZMod b) : ({mesh x (incidences (ring 1 i))} : Multiset ℕ) =
      if i ∈ x then {7} else {6} := by
    rw [ring_corners]
    by_cases hi : i ∈ x <;>
      simp [bit,hi,show 1≠b by omega, show 1<b by omega,show 1≤b by omega]
  have mid (k : ℕ) (h : k ∈ Finset.Ico 2 b) : rowBag x k = b • ({6} : Multiset ℕ) := by
    obtain ⟨a,c⟩ := Finset.mem_Ico.mp h
    simp [rowBag,ring_corners,c.ne,c,c.le,show k≠1 by omega,show k≠0 by omega,
      show 0<k by omega,ZMod.card]
  have last : rowBag x b = b • ({5} : Multiset ℕ) := by
    simp [rowBag,ring_corners,show b≠1 by omega,show b≠0 by omega,show 0<b by omega,ZMod.card]
  have fst' : rowBag x 1 = x.card • ({7} : Multiset ℕ) + (b-x.card) • ({6} : Multiset ℕ) := by
    have compl : (Finset.univ.filter (fun i => i ∉ x)) = xᶜ := by ext; simp
    simp only [rowBag,fst,Finset.sum_ite,Finset.sum_const,compl,Finset.card_compl,ZMod.card,
      show (Finset.univ.filter (fun i => i ∈ x)) = x by ext; simp]
  have tips : (∑ i ∈ x, ({mesh x (incidences (tip i))} : Multiset ℕ)) =
      x.card • ({3} : Multiset ℕ) := by
    rw [← Finset.sum_const]; exact Finset.sum_congr rfl (fun i h => by rw [tip_corners x i h])
  rw [inside,pole_corners,fst',last,tips,Finset.sum_congr rfl mid,Finset.sum_const,Nat.card_Ico]
  rfl

end Recognition.RevisionDisk.Cycle
