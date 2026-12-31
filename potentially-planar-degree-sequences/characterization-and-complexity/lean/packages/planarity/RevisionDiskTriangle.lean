import StackedTableShell
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Fintype.Pi

/-! Stacked disks along an edge. Lengths are indexed by half their
actual length. The existing Rule theorem converts every profile below
to actual stacked disks and their edge lists. -/
namespace Recognition.RevisionDisk
open StackedQuota
local notation "Bag" => Multiset ℕ
open Multiset (replicate)
set_option maxHeartbeats 800000

theorem flipRule {x P} (h : Rule x P) :
    Rule ⟨x.b,x.a,x.c⟩ P := by
  induction h with
  | empty => exact .empty
  | @split p q s P Q S k _ _ _ e p' q' s' =>
    have z := Rule.split p' s' q' (k := k) (by simp only; omega)
    simp only [merge] at *
    rw [add_right_comm _ S Q] at z
    rw [show 1 + p.b + q.a = 1 + p.b + q.a from rfl,
        show 1 + q.b + s.a = 1 + s.a + q.b by omega]
    exact z

def seam (p q : Quota) : Bag := ↑[2+p.a+q.a,2+p.b+q.b,2+p.c+q.c]

theorem glued {x y P Q} (l : Rule x P) (r : Rule y Q) (hP : 0 < P.card) :
    Accepts (seam y x + Q + P) := by
  cases l with
  | empty => simp at hP
  | @split p q s P M S k hp hq hs e =>
    refine ⟨y,p,⟨s.b,s.a,s.c⟩,q,Q,P,S,M,r,hp,flipRule hs,hq,?_⟩
    have H : (corners y p ⟨s.b,s.a,s.c⟩ q : Bag) =
        seam y (merge p q s) + {k} := by
      unfold seam corners merge
      rw [show ({k} : Bag) = ↑[k] by rfl,Multiset.coe_add]
      congr 1
      simp only [List.cons_append,List.nil_append,List.cons.injEq,and_true]
      omega
    rw [H]
    ac_rfl

theorem chain (n : ℕ) :
    Rule ⟨n+1,n+1,1⟩ ({3} + replicate n 4) := by
  induction n with
  | zero => simpa [merge] using Rule.split Rule.empty Rule.empty Rule.empty rfl
  | succ n ih =>
    have z := Rule.split ih Rule.empty Rule.empty rfl
    simpa [merge,Multiset.replicate_succ,← Multiset.singleton_add,
      add_assoc,add_comm,add_left_comm] using z

/-- Interior of the side face p A q, with a chain of length n+1. -/
theorem side (n : ℕ) :
    Rule ⟨2,1,3⟩
      ({n+1+5} + {n+1+4} + {3} + replicate (n+1) 4) := by
  have w := Rule.split Rule.empty Rule.empty (chain n) rfl
  have v := Rule.split Rule.empty Rule.empty w rfl
  have u := Rule.split Rule.empty Rule.empty v rfl
  simp only [merge, add_zero] at u
  simpa [Multiset.replicate_succ,← Multiset.singleton_add,add_assoc,
    add_comm,add_left_comm] using u

def quota (m : ℕ) : Quota := ⟨2*m,m,if m=0 then 0 else 3⟩

def common (m s : ℕ) : Bag :=
  replicate (min 1 m) 6 + replicate (m-1) 9 +
    replicate m 3 + replicate (2*s) 4

def code (L : Bag) : Bag :=
  L.map (fun x => 2*x+5) + L.map (fun x => 2*x+4)

def interior (L : Bag) : Bag := common L.card L.sum + code L

theorem common_step (m s d : ℕ) :
    common (m+1) (d+s) =
      {3 + (quota m).c + 0 + 3} + common m s + {3} + replicate (2*d) 4 := by
  cases m with
  | zero =>
    simp [common,quota,Nat.mul_add,Multiset.replicate_add,add_assoc,add_comm,add_left_comm]
  | succ m =>
    simp only [common,quota,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
      Nat.mul_add,Multiset.replicate_add, Nat.reduceAdd, min_eq_left (show 1 ≤ m+1 by omega),
      min_eq_left (show 1 ≤ m+1+1 by omega)]
    simp [add_assoc,add_comm,add_left_comm]
    exact Multiset.cons_swap ..

theorem strip (L : Bag) (pos : ∀ d ∈ L, 0 < d) :
    Rule (quota L.card) (interior L) := by
  induction L using Multiset.induction_on with
  | empty => simpa [quota,interior,common,code] using Rule.empty
  | @cons d L ih =>
    have h := ih (by intro x hx; exact pos x (by simp [hx]))
    have hd := pos d (by simp)
    have side' := side (2*d-1)
    rw [Nat.sub_add_cancel (show 1 ≤ 2*d by omega)] at side'
    have z := Rule.split h Rule.empty side' rfl
    have q : quota (L.card+1) = merge (quota L.card) ⟨0,0,0⟩ ⟨2,1,3⟩ := by
      simp [quota,merge]; omega
    simp only [interior,Multiset.card_cons,Multiset.sum_cons,common_step,q,code,
      Multiset.map_cons]
    simp only [← Multiset.singleton_add]
    simp only [interior,code] at z
    convert z using 1
    simp only [add_zero]
    ac_rfl

@[simp] theorem size_interior (L : Bag) : (interior L).card = 4*L.card+2*L.sum := by
  simp [interior,common,code]; omega

def decode (d : ℕ) : ℕ := (d-4)/2

theorem decode_code (L : Bag) : (code L).map decode = L + L := by
  simp only [code,Multiset.map_add,Multiset.map_map, Multiset.map_id,
    show decode ∘ (fun x => 2*x+5) = id by funext x; simp [decode] ; omega,
    show decode ∘ (fun x => 2*x+4) = id by funext x; simp [decode]]

/-- The three seam entries cannot hide a nonzero discrepancy, as every
excess letter occurs twice. An excess of just one letter is impossible
because total weight and cardinality agree. -/
theorem decode_small {L R U V : Bag} (size : L.card = R.card)
    (weight : L.sum = R.sum) (small : V.card ≤ 3)
    (eq : code L + U = code R + V) : L = R := by
  have hm := congrArg (Multiset.map decode) eq
  simp only [Multiset.map_add,decode_code] at hm
  have sub : (L-R)+(L-R) ≤ V.map decode := by
    apply Multiset.le_iff_count.mpr
    intro a
    have hi := congrArg (Multiset.count a) hm
    simp only [Multiset.count_add,Multiset.count_sub] at hi ⊢
    omega
  have bound := Multiset.card_le_card sub
  simp only [Multiset.card_add,Multiset.card_map] at bound
  have hL := Multiset.sub_add_inter L R
  have hR := Multiset.sub_add_inter R L
  rw [Multiset.inter_comm R L] at hR
  have cardEq : (L-R).card = (R-L).card := by
    have l := congrArg Multiset.card hL
    have r := congrArg Multiset.card hR
    simp only [Multiset.card_add] at l r
    omega
  have sumEq : (L-R).sum = (R-L).sum := by
    have l := congrArg Multiset.sum hL
    have r := congrArg Multiset.sum hR
    simp only [Multiset.sum_add] at l r
    omega
  have H : L - R = R - L := by
    by_cases z : (L-R).card = 0
    · rw [Multiset.card_eq_zero.mp z,Multiset.card_eq_zero.mp (cardEq.symm.trans z)]
    obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp (show (L-R).card = 1 by omega)
    obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp (show (R-L).card = 1 by omega)
    simp only [ha,hb,Multiset.sum_singleton] at sumEq
    rw [ha,hb,sumEq]
  rw [H,hR] at hL
  exact hL.symm
end Recognition.RevisionDisk
