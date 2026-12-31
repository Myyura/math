import HalfBound.Split
import HalfBound.BetterLow
import HalfBound.LowWedge

/-! Completing the high and low parts.  The only contact between the
two drawings, if needed, is a single bridge.  In that case the two
marked degrees are restored on the same vertices that were lowered. -/

namespace HalfBound
open SparseBoundary

def MPlan (m : Multiset ℕ) := ∃ d : List ℕ, (d : Multiset ℕ) = m ∧ Planaric d

theorem MPlan.out {m : Multiset ℕ} (h : MPlan m)
    {d : List ℕ} (e : (d : Multiset ℕ) = m) : Planaric d := by
  obtain ⟨s,eq,hp⟩ := h
  exact (planaric_perm (Multiset.coe_eq_coe.mp (e.trans eq.symm))).mpr hp

private theorem castHead (a : ℕ) (d : List ℕ) :
    ((a::d : List ℕ) : Multiset ℕ) = a ::ₘ (d : Multiset ℕ) := rfl

theorem MPlan.head {v : ℕ} {m : Multiset ℕ} (h : MPlan (v ::ₘ m)) :
    Planaric (v::m.toList) :=
  h.out (by rw [castHead,Multiset.coe_toList])

theorem MPlan.append {m n : Multiset ℕ} (p : MPlan m) (q : MPlan n) :
    MPlan (m + n) := by
  obtain ⟨d,rfl,g⟩ := p
  obtain ⟨e,rfl,h⟩ := q
  exact ⟨d++e,rfl,planaric_append g h⟩

private theorem splice {a b : ℕ} {m n : Multiset ℕ}
    (hp : MPlan (a::ₘm)) (hq : MPlan (b::ₘn)) :
    MPlan ((a+1)::ₘ(b+1)::ₘ(m+n)) := by
  refine ⟨_,?_,bridge hp.head hq.head⟩
  rw [castHead,castHead,← Multiset.coe_add,Multiset.coe_toList,Multiset.coe_toList]

/-- Attach a drawing at the unique apex whose demand is still unfilled.
This also works for D=0, with a singleton of degree zero. -/
theorem raise_apex {v D : ℕ} {r : List ℕ} {A B C T f t : ℕ}
    (base : MPlan (((v::r : List ℕ) : Multiset ℕ) + extrasD A B C T))
    (ap : Planaric (D::(List.replicate f 5 ++ List.replicate t 2))) :
    MPlan ((((v+D)::r : List ℕ) : Multiset ℕ) + extrasD A B (C+f) (T+t)) := by
  rw [castHead,Multiset.cons_add] at base
  refine ⟨_,?_,wedge base.head ap⟩
  rw [castHead,castHead,Multiset.cons_add,← Multiset.coe_add,Multiset.coe_toList,
    ← Multiset.coe_add,Multiset.coe_replicate,Multiset.coe_replicate]
  congr 1
  unfold extrasD
  rw [Multiset.replicate_add,Multiset.replicate_add]
  ac_rfl

private theorem lowM (t a b c : ℕ) (ht : 4 ≤ t) (even : (a+c)%2=0) :
    MPlan (extrasD a b c t) := by
  refine ⟨_,?_,better_low t a b c ht even⟩
  unfold extrasD
  simp only [← Multiset.coe_add,Multiset.coe_replicate]
  ac_rfl

private theorem marked_low {l a b c : ℕ} (mark : l = 2 ∨ l = 4)
    (even : (a+c)%2 = 0) : MPlan (l ::ₘ extrasD a b c 4) := by
  rcases mark with rfl|rfl
  · have e : extrasD a b c (4+1) = 2 ::ₘ extrasD a b c 4 := by
      unfold extrasD
      rw [Multiset.replicate_succ, Multiset.add_cons]
    rw [← e]
    exact lowM _ _ _ _ (by decide) even
  · have e : extrasD a (b+1) c 4 = 4 ::ₘ extrasD a b c 4 := by
      unfold extrasD
      rw [Multiset.replicate_succ,Multiset.add_cons,Multiset.cons_add,Multiset.cons_add]
    rw [← e]
    exact lowM _ _ _ _ (by decide) even

private theorem totals {a b c A B C T : ℕ} (aa : A ≤ a) (bb : B ≤ b) (cc : C ≤ c) :
    extrasD A B C T + extrasD (a-A) (b-B) (c-C) 4 =
    Multiset.replicate (T+4) 2 + extrasD a b c 0 := by
  unfold extrasD
  rw [Multiset.replicate_zero,add_zero, Multiset.replicate_add T]
  have eq (x y z : ℕ) (le : x ≤ y) :
      Multiset.replicate y z = Multiset.replicate x z + Multiset.replicate (y-x) z := by
    rw [← Multiset.replicate_add, Nat.add_sub_of_le le]
  rw [eq _ _ 3 aa,eq _ _ 4 bb,eq _ _ 5 cc]
  ac_rfl

/-- Complete the remaining low vertices using four twos, with or
without the parity correction. The resulting graph realizes the exact
input multiset in the prescribed list order. -/
theorem assemble {h : List ℕ} (sp : Split h) {A B C T : ℕ}
    (aa : A ≤ sp.a) (bb : B ≤ h.count 4) (cc : C ≤ sp.c)
    (evenA : A%2=0) (evenC : C%2=0)
    (done : MPlan ((sp.high : Multiset ℕ) + extrasD A B C T)) :
    Planaric (List.replicate (T+4) 2 ++ h) := by
  have parity : (sp.a - A + (sp.c - C))%2 = 0 := by have := sp.even; omega
  have balance := totals (T:=T) aa bb cc
  rcases sp.repr with ⟨plain,_⟩|⟨v,r,l,perm,raised,mark,_⟩
  · have un := done.append (lowM 4 _ (h.count 4-B) _ le_rfl parity)
    apply un.out
    rw [← Multiset.coe_add,Multiset.coe_replicate,plain,
      add_assoc (↑sp.high : Multiset ℕ) (extrasD A B C T), balance]
    ac_rfl
  · rw [Multiset.coe_eq_coe.mpr perm,castHead,Multiset.cons_add] at done
    have un := splice done (marked_low (b:=h.count 4-B) mark parity)
    apply un.out
    rw [← Multiset.coe_add,Multiset.coe_replicate,raised,
      Multiset.add_cons,Multiset.add_cons,add_assoc (↑r : Multiset ℕ) (extrasD A B C T),balance]
    congr 2
    ac_rfl

end HalfBound
