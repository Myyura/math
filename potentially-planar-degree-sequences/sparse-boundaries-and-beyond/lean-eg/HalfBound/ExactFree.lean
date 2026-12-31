import HalfBound.ExactPayments
import HalfBound.ExactScreenRuntime

/-! Taking the free fours first. Zero capacities are deleted from the
list used for the numerical tests and restored by the lifting map. -/
namespace HalfBound

private def active (s : Slots) := s.filter (fun e => e.2 != 0)

private theorem nilCoin : Coin 0 0 0 0 0 := .mixed 0 0 0 0 (.inl rfl)

private theorem step_all {k f a b c t A B C T J K : Nat} {s : Slots} {flag : Bool}
    (free : flag=true → f=0)
    (one : Coin k a b c t) (rest : AllPay s A B C T) (eq : f+k=K) (tot : f+b+B=J) :
    AllPay ((flag,K)::s) (a+A) J (c+C) (t+T) := by
  rw [← eq,← tot]
  exact .cons free one rest

private theorem free_slots (s : Slots) (b : Nat) :
    ∃ (w : Nat) (r : List Nat), w≤b ∧ r.length ≤ (active s).length ∧
      (w>0 → r.length ≤ extras (active s)) ∧
      r.sum+b=units s+w ∧
      ∀ A B C T, Coins r A B C T → AllPay s A (b-w+B) C T := by
  induction s generalizing b with
  | nil =>
    refine ⟨b,[],le_rfl,le_rfl,fun _ => Nat.zero_le _,by simp [units],?_⟩
    intro _ _ _ _ h
    cases h
    simp only [Nat.sub_self,Nat.add_zero]
    exact .nil
  | cons head s ih =>
    obtain ⟨flag,k⟩ := head
    let f := if flag then 0 else min k b
    have free : flag=true → f=0 := by intro h; simp [f,h]
    have cap : f ≤ k ∧ f ≤ b := by unfold f; split <;> omega
    obtain ⟨w,r,wb,len,ex,vol,lift⟩ := ih (b-f)
    have ue : units ((flag,k)::s) = k + units s := by simp [units]
    by_cases full : f=k
    · have mon : (active s).length ≤ (active ((flag,k)::s)).length ∧
          extras (active s) ≤ extras (active ((flag,k)::s)) := by
        by_cases h : k=0
        · simp [active,h]
        · cases flag <;> simp [active,h,extras]
      refine ⟨w,r,by omega,by omega,fun p => Nat.le_trans (ex p) mon.2,by omega,?_⟩
      intro A B C T work
      have cut := step_all (J:=b-w+B) (K:=k) free nilCoin (lift A B C T work)
        (by omega) (by omega)
      simpa only [Nat.zero_add] using cut
    have nz : k ≠ 0 := by omega
    have add : active ((flag,k)::s) = (flag,k)::active s := by simp [active,nz]
    refine ⟨w,(k-f)::r,by omega,?_,?_,?_,?_⟩
    · rw [add,List.length_cons,List.length_cons]; omega
    · intro pw
      have yes : flag = true := by
        by_contra h
        have eq : f=min k b := by simp [f,h]
        omega
      have e := ex pw
      rw [add,yes,List.length_cons]
      simp only [extras,List.countP_cons,ite_true] at e ⊢
      omega
    · rw [List.sum_cons]; omega
    · intro A B C T work
      cases work with
      | cons head tail =>
        exact step_all free head (lift _ _ _ _ tail) (by omega) (by omega)

theorem prepare_slots {s : Slots} {N d : Nat} (b : Nat)
    (len : (s.filter (fun e => e.2 != 0)).length ≤ N+1)
    (ex : extras (s.filter (fun e => e.2 != 0)) ≤ 6)
    (pos : d>0 → (s.filter (fun e => e.2 != 0)).length ≤ N-1 ∧
      extras (s.filter (fun e => e.2 != 0)) ≤ 3)
    (small : N≤4 → (s.filter (fun e => e.2 != 0)).length ≤ N) :
    ∃ (w : Nat) (r : List Nat), w≤b ∧ (N≤4 → w=b) ∧ r.length ≤ payLimit N w d ∧
      r.sum+b=units s+w ∧ ∀ A B C T, Coins r A B C T → AllPay s A (b-w+B) C T := by
  by_cases few : N≤4
  · obtain ⟨w,r,wb,rl,_,vol,lift⟩ := free_slots s 0
    rw [show w=0 by omega] at vol lift
    unfold active at rl
    refine ⟨b,r,le_rfl,fun _ => rfl,?_,by omega,?_⟩
    · unfold payLimit
      rw [ite_eq_left few]
      split
      · exact Nat.le_trans rl (pos (by omega)).1
      · exact Nat.le_trans rl (small few)
    · simpa only [Nat.sub_self] using lift
  obtain ⟨w,r,wb,rl,re,vol,lift⟩ := free_slots s b
  refine ⟨w,r,wb,by omega,?_,vol,lift⟩
  unfold active at rl re
  unfold payLimit
  rw [ite_eq_right few]
  split_ifs <;> omega

end HalfBound

