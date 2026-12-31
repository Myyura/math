import Splice
import Restore
import Chain
import Apex

/-!
Completing the two strip constructions. Use the selected apex drawing,
pad by subdivision, replace one two per icosahedron, then insert every
remaining pair of fives in one chain. Unplaced fours cost at most one two.
-/
namespace HalfBound.Strict
open SparseBoundary PlanarDegreeSequences

set_option maxHeartbeats 1600000

private theorem insert_icosa {m : Multiset ℕ} {k r : ℕ}
    (base : MPlan (Multiset.replicate (r+k) 2 + m)) :
    MPlan (Multiset.replicate r 2 + (Multiset.replicate (12*k) 5 + m)) := by
  induction k generalizing r with
  | zero => simpa using base
  | succ k ih =>
    rw [show r + k.succ = r+1+k by omega] at base
    have pre := ih base
    rw [Multiset.replicate_succ, Multiset.cons_add] at pre
    have ico : MPlan (Multiset.replicate 12 5) :=
      ⟨_,Multiset.coe_replicate 12 5,icosa⟩
    have post := splice pre ico ⟨5,by simp,by decide⟩
    rw [Nat.mul_succ,Multiset.replicate_add]
    convert post using 1
    ac_rfl

private theorem insert_chain {m : Multiset ℕ} {r i : ℕ} (big : 3≤r)
    (base : MPlan (Multiset.replicate (r-(if i=0 then 0 else 1)) 2 + m)) :
    MPlan (Multiset.replicate r 2 + (Multiset.replicate (2*i) 5 + m)) := by
  by_cases zero : i=0
  · simpa [zero] using base
  rw [ite_eq_right zero] at base
  have old : Planaric (List.replicate (r-1) 2 ++ m.toList) :=
    base.out (by rw [←Multiset.coe_add,Multiset.coe_replicate,Multiset.coe_toList])
  have final := chain_pair (g:=5) old (by omega) (by decide) (i-1)
  rw [show r-1+5-4=r by omega] at final
  rw [show 2*i=2*(i-1)+1+1 by omega,Multiset.replicate_succ,
    Multiset.replicate_succ,Multiset.cons_add,Multiset.cons_add]
  refine ⟨_,?_,final⟩
  simp only [←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_replicate,Multiset.coe_toList]

private theorem insert_fives {m : Multiset ℕ} {u v j G : ℕ}
    (pos : 0<v) (big : 3 ≤ G)
    (base : MPlan (Multiset.replicate u 2 + (v::ₘm)))
    (cost : u + (if j%6=0 then 0 else 1) ≤ G + j/6) :
    MPlan (Multiset.replicate G 2 + (Multiset.replicate (2*j) 5 + (v::ₘm))) := by
  let r := G-(if j%6=0 then 0 else 1)
  have pad : u ≤ r+j/6 := by unfold r; split_ifs at cost ⊢ <;> omega
  have p : Planaric (List.replicate u 2 ++ (v::m.toList)) := by
    apply base.out
    rw [←Multiset.coe_add,Multiset.coe_replicate]
    change _ + v ::ₘ (m.toList : Multiset ℕ) = _
    rw [Multiset.coe_toList]
  have ext := planaric_add_twos p ⟨v,by simp,pos⟩ (r+j/6-u)
  rw [←List.append_assoc,←List.replicate_add,Nat.sub_add_cancel pad] at ext
  have reg : MPlan (Multiset.replicate (r+j/6) 2 + (v::ₘm)) := by
    refine ⟨_,?_,ext⟩
    rw [←Multiset.coe_add,Multiset.coe_replicate]
    change _ + v ::ₘ (m.toList : Multiset ℕ) = _
    rw [Multiset.coe_toList]
  have done := insert_chain (i:=j%6) big (insert_icosa (k:=j/6) reg)
  rw [show 2*j=2*(j%6)+12*(j/6) by omega,Multiset.replicate_add,add_assoc _ _ (v::ₘm)]
  exact done

theorem finish_strict {h : List ℕ} {v x y d w f t B j C u G : ℕ} {s : Multiset ℕ}
    (hp : 16 ≤ h.length) (core : ∀ i ∈ h, 3 ≤ i) (sum : h.sum+12=6*h.length)
    (big : 5 ≤ G)
    (base : MPlan ((v::ₘs)+extrasD (2*x) (h.count 4-w+B) C u))
    (eq : (h : Multiset ℕ)=((v+2*d)::ₘs)+extrasD (2*x) (h.count 4) (2*y) 0)
    (hw : w≤h.count 4) (hb : B≤w) (hy : C+2*j+2*f=2*y)
    (budget : t+u+(if j%6=0 then 0 else 1)+(if B<w then 1 else 0) ≤ G+j/6)
    (apex : ExtPay d f t) : T h ≤ G := by
  have atV : 0 < v+2*d := by
    have mem : v+2*d ∈ h := by
      apply Multiset.mem_coe.mp
      rw [eq]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_self _ _))
    have := core _ mem
    omega
  have raised :
      MPlan (((v+2*d)::ₘs) + extrasD (2*x) (h.count 4-w+B) (C+2*f) (u+t)) := by
    have cast (a : ℕ) : ((a::s.toList : List ℕ) : Multiset ℕ) = a ::ₘ s :=
      congrArg (Multiset.cons a) (Multiset.coe_toList s)
    rw [←cast] at base ⊢
    exact raise_apex base (ext_payment apex)
  let m := s + (Multiset.replicate (2*x) 3 + Multiset.replicate (h.count 4-w+B) 4 +
    Multiset.replicate (C+2*f) 5)
  have before : MPlan (Multiset.replicate (u+t) 2 + ((v+2*d)::ₘm)) := by
    rw [add_comm,←Multiset.cons_add]
    rw [add_assoc]
    exact raised
  have cost : u+t+(if j%6=0 then 0 else 1) ≤ (G-(if 0<w-B then 1 else 0))+j/6 := by
    split_ifs at budget ⊢ <;> omega
  have done := insert_fives atV (by split_ifs <;> omega) before cost
  refine restore (s:=w-B) hp core sum (by omega) ?_ done
  rw [eq]
  unfold extrasD m
  rw [show 2*y=C+2*f+2*j by omega, Multiset.replicate_add (C+2*f),
    show Multiset.replicate (h.count 4) 4 =
      Multiset.replicate (h.count 4-w+B) 4 + Multiset.replicate (w-B) 4 by
        rw [←Multiset.replicate_add]; congr 1; omega]
  simp only [Multiset.replicate_zero,add_zero,←Multiset.singleton_add]
  ac_rfl

#print axioms finish_strict
end HalfBound.Strict

