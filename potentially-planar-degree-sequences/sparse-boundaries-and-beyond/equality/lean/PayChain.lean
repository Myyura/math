import HalfBound.ExactPay

/-!
Lift a plain cubic allocation to chains. The support of each occupied
edge and the number of units paid stay unchanged. Any subset of the
cubic pairs can become quartic, and one occupied edge can receive all
the prescribed pairs of fives.
-/
namespace HalfBound.Strict
set_option maxHeartbeats 500000

private theorem plain_head {k x y z t : Nat} (c : Coin k x y z t) (hy : y=0) (hz : z=0) :
    ∃ (H : Nat) (del : Bool), x=2*H ∧ k=2*H-del.toNat+t := by
  cases c with
  | mixed a b j t ok => exact ⟨a,false,rfl,by simp; omega⟩
  | single a t => exact ⟨a+1,true,by omega,by simp; omega⟩
  | fours b t pos => omega
  | chain a b j t del non => exact ⟨a,del,rfl,by omega⟩
  | ico prev => omega

private theorem lift_chains {s : List Nat} {x y z t : Nat} (pay : Coins s x y z t)
    (hy : y=0) (hz : z=0) (a b j : Nat) (hx : x=2*(a+b))
    (pos : 0<a+b ∨ j=0) :
    Coins s (2*a) (2*b) (2*j) (t+b) := by
  induction pay generalizing a b j with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩ := show a=0 ∧ b=0 ∧ j=0 by omega
    exact .nil
  | @cons k u v w p A B C T s head tail ih =>
    obtain ⟨H,del,degree,load⟩ := plain_head head (by omega) (by omega)
    by_cases empty : H=0
    · have rest := ih (by omega) (by omega) a b j (by omega) pos
      exact Coins.cons_at head rest rfl (by omega) (by omega) (by omega) (by omega)
    let h := min a H
    let l := H-h
    have fit : h≤a ∧ l≤b ∧ h+l=H := by unfold l h; omega
    have rest := ih (by omega) (by omega) (a-h) (b-l) 0 (by omega) (.inr rfl)
    exact Coins.cons_at (.chain h l j p del (by omega)) rest
      (by omega) (by omega) (by omega) (by omega) (by omega)

theorem pay_chain {s : List Nat} {m V a b j : Nat}
    (len : s.length ≤ m) (vol : s.sum=V) (enough : 2*(a+b)≤V) (pos : 0<a+b) :
    ∃ t, Coins s (2*a) (2*b) (2*j) t ∧ t ≤ V-a-min (a+b) (payPairs V m) := by
  obtain ⟨t,pay,cost⟩ := pay_two len vol enough
  exact ⟨t+b,lift_chains pay rfl rfl a b j rfl (.inl pos),by omega⟩

#print axioms pay_chain
end HalfBound.Strict
