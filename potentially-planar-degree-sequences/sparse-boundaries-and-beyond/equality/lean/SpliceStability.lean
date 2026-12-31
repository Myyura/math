import Mathlib.Tactic.ClearExcept
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.SplitIfs
import HalfBound.ExactScreenRuntime

/-!
Dichotomy for the order, using the costs of the three strip constructions.
No enumeration of degree lists or numerical parameters is used here.
-/
namespace HalfBound.Strict
set_option maxHeartbeats 2000000

theorem edge_limits {N w d m : ℕ} (hn : 2 ≤ N) (length : m=payLimit N w d) :
    1 ≤ m ∧ m ≤ N+1 ∧ (0<w → m ≤ 6) ∧ (0<d → m ≤ N-1) := by
  unfold payLimit at length
  split_ifs at length <;> omega

/-- If every loaded edge can receive a cubic pair, one can put
as many of the fives inside its strips as the common width allows. -/
theorem full_cost {N x b y w d T δ V m f t l : ℕ}
    (hn : 2 ≤ N) (hd : d ≤ y+(if N=2 then 1 else 0)-x)
    (vol : V+d+(if N=2 then 1 else 0)=3*x+w+y)
    (length : m=payLimit N w d)
    (ap : f=if 3≤d then d-1 else 0) (fee : t=min (2*d) 4)
    (near : N+2*x+b+2*y ≤ 2*T+5+2*δ) (over : x<T)
    (room : 2*x+w+m ≤ V+1)
    (chosen : l=min (y-f) ((V+1-2*x-w-m)/2))
    (cost : T+(y-f-l)/6 ≤ t+(V-2*x-w-l)+(if (y-f-l)%6=0 then 0 else 1)) :
    N+2*x+b+2*y ≤ 39+6*δ ∧ (d=0 → N+2*x+b+2*y ≤ 23+6*δ) := by
  obtain ⟨hm,mn,_,_⟩ := edge_limits hn length
  have cap : t≤d+2 ∧ 2*t≤d+6 ∧ (d=0 → t=0 ∧ f=0) ∧ (d>0 → f<d) := by
    clear * - ap fee
    split at ap <;> omega
  have miss : l < y-f := by
    by_cases no : l < y-f
    · exact no
    rw [show y-f-l=0 by omega] at cost
    simp only [Nat.zero_mod, ite_true,Nat.add_zero,Nat.zero_div] at cost
    by_cases zd : d=0
    · obtain ⟨_,_⟩ := cap.2.2.1 zd
      omega
    · have := cap.2.2.2 (by omega)
      split_ifs at hd vol <;> omega
  have units : 2*l+m+2*x+w ≥ V := by omega
  have bills : T+2*x+w+l ≤ t+V+1 := by
    have ok : 2*x+w+l ≤ V := by omega
    split at cost <;> omega
  have a : x+y+b ≤ 8+2*t+2*δ-d := by omega
  have c : N+b ≤ 11+2*δ := by omega
  constructor
  · omega
  · intro zd
    obtain ⟨zt,_⟩ := cap.2.2.1 zd
    have xx : N+b ≤ 7+2*δ := by omega
    omega

/-- In the partial-coverage case one can bound p itself. -/
theorem partial_cost {N x b y w d T δ V m f t : ℕ}
    (hn : 2 ≤ N) (hw : w ≤ b) (vol : V+d+(if N=2 then 1 else 0)=3*x+w+y)
    (length : m=payLimit N w d)
    (fee : t≤4 ∧ t≤d+2 ∧ 12*t+2*f ≤ 12*d+24 ∧
      (d=0 → f=0 ∧ t=0) ∧ (12*t+2*f ≤ 12*d ∨ y≤23))
    (near : N+2*x+b+2*y ≤ 2*T+5+2*δ) (large : 18 < T) (short : x<m)
    (room : 2*x≤V)
    (first : T+(y-f)/6 ≤ t+1+(if 0<w then 1 else 0)+(V-x-min x (payPairs V m)))
    (second : x ≤ payPairs V m →
      T+(y-f)/6 ≤ t+1+(if V<w+2*x+m then 1 else 0)+
        max (2*(m-x)) (max (V+(m-x)-2*x-w) (m-1))) :
    N+2*x+b+2*y ≤ 69+12*δ := by
  obtain ⟨_,mn,six,ltd⟩ := edge_limits hn length
  obtain ⟨t4,td,cap,zero,either⟩ := fee
  have le : V+d ≤ 3*x+w+y := by omega
  by_cases enough : x ≤ payPairs V m
  · rw [min_eq_left enough] at first
    by_cases pos : 0<w
    · have sm := six pos
      specialize second enough
      rw [ite_eq_left pos] at first
      have a : N+b+2*((y-f)/6)+2*d ≤ 9+2*δ+2*t+2*w := by omega
      by_cases left : V<w+2*x+m
      · rw [ite_eq_left left] at second
        have h : T ≤ t+2+(V+(m-x)-2*x-w) := by omega
        have := show x+y ≤ d+6 by omega
        omega
      rw [ite_eq_right left] at second
      have h : T+(y-f)/6 ≤ t+1+(V+(m-x)-2*x-w) := by omega
      have c : N+b+2*x+2*((y-f)/6)+2*d ≤ 7+2*δ+2*t+2*m := by omega
      clear * - either td a c mn sm hw
      rcases either with efficient|few
      · have k : (y-f)/6 + d ≤ 4+δ+t := by omega
        omega
      · omega
    · rw [ite_eq_right pos] at first
      have a : N+b+2*((y-f)/6)+2*d ≤ 7+2*δ+2*t := by omega
      clear * - cap a zero short mn ltd hn
      by_cases z : d=0
      · obtain ⟨_,_⟩ := zero z
        omega
      · specialize ltd (by omega)
        omega
  · rw [min_eq_right (by omega : payPairs V m ≤ x)] at first
    have pairs : V ≤ 2*payPairs V m+m := by unfold payPairs; omega
    by_cases pos : 0<w
    · have sm := six pos
      rw [ite_eq_left pos] at first
      omega
    rw [ite_eq_right pos] at first
    have small : x+y+b ≤ 14+2*δ := by omega
    have cost : T ≤ 3+2*x+y := by omega
    omega

#print axioms full_cost
#print axioms partial_cost
end HalfBound.Strict
