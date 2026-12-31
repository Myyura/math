import HalfBound.ExactScreenRuntime

/-! The universal implication of each finite test. The only large computation
is the closed Boolean statement Screened, checked in FiniteChecks.Screen.
All correctness lemmas below are kernel proofs for arbitrary inputs. -/
namespace HalfBound
namespace Tests

private theorem fee_mono {a b : Nat} (le : a ≤ b) : fourFee a ≤ fourFee b := by
  unfold fourFee
  split <;> split <;> omega

private def LocalPlan (s : List Nat) (x w j t G : Nat) : Prop :=
  ∃ l r A B C T, Coins s A B C T ∧ A+2*l=2*x ∧ B≤w ∧ C+2*r=2*j ∧
    t+T+lowFee l r+fourFee (w-B) ≤ G

private theorem reserve_sound {s : List Nat} {m V x w j t G l : Nat}
    (len : s.length ≤ m) (vol : s.sum = V) (ok : reserve m V x w j t G l = true) :
    LocalPlan s x w j t G := by
  simp only [reserve,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.any_eq_true,List.mem_range] at ok
  obtain ⟨⟨lx,eh⟩,choices⟩ := ok
  rcases choices with cheap | ⟨pairs, mix | ⟨⟨pos,big⟩,r,lim,space,room,budget⟩⟩
  · obtain ⟨T,pay,cost⟩ := pay_two len vol eh
    refine ⟨l,j,_,_,_,_,pay,by omega,by omega,by omega,?_⟩
    rw [Nat.sub_zero]
    omega
  · obtain ⟨B,T,pay,bw,left,cost⟩ := pay_three len vol eh pairs w
    have fee := fee_mono left
    exact ⟨l,j,_,_,_,_,pay,by omega,bw,by omega,by omega⟩
  · have db : x-l+r ≤ payPairs V m := by omega
    have cap := pay_four len vol pos big db space room
    refine ⟨l,j-r,_,_,_,_,cap,by omega,by omega,by omega,?_⟩
    simpa only [Nat.sub_self,fourFee,ite_true,Nat.add_zero] using budget

private theorem test_sound {s : List Nat} {m V x w j t G : Nat}
    (len : s.length ≤ m) (vol : s.sum = V) (ok : test m V x w j t G = true) :
    LocalPlan s x w j t G := by
  rw [test,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  rcases ok with cheap | ⟨l,_,choice⟩
  · exact ⟨x,j,_,_,_,_,pay_one s,by omega,by omega,by omega,
      by simpa only [vol,Nat.sub_zero] using cheap⟩
  · exact reserve_sound len vol choice

private theorem cap_valid {d f t : Nat} (mem : (f,t) ∈ caps d) : ApexPay d f t := by
  unfold caps at mem
  unfold ApexPay
  split at mem
  · simp at mem
    omega
  · split at mem <;> simp at mem <;> omega

private def Plan (s : List Nat) (x w y d G : Nat) : Prop :=
  ∃ f t l j A B C T, ApexPay d f t ∧ Coins s A B C T ∧
    A+2*l=2*x ∧ B≤w ∧ C+2*j+2*f=2*y ∧ t+T+lowFee l j+fourFee (w-B) ≤ G

private theorem after_sound {s : List Nat} {m u x w y d G f t : Nat}
    (len : s.length ≤ m) (vol : s.sum=u)
    (cap : ApexPay d f t) (ok : after m u x w y G (f,t)=true) :
    Plan s x w y d G := by
  simp only [after,Bool.and_eq_true,List.any_eq_true,List.mem_range,
    decide_eq_true_eq] at ok
  obtain ⟨fy,q,bound,⟨avail,enough⟩,ok⟩ := ok
  obtain ⟨r,rl,rv,lift⟩ := pay_ico (V:=u-4*q) len (by omega) enough
  obtain ⟨l,j,A,B,C,T,pay,hx,bw,hy,budget⟩ := test_sound rl rv ok
  exact ⟨f,t,l,j,_,_,_,_,cap,lift _ _ _ _ pay,hx,bw,by omega,budget⟩

private theorem run_sound {s : List Nat} {N x b y w d b' : Nat}
    (len : s.length ≤ payLimit N w d)
    (vol : s.sum+d+(if N=2 then 1 else 0)=3*x+w+y)
    (smaller : b'≤b) (ok : run N x w y d b' = true) :
    Plan s x w y d ((N+2*x+b+2*y-4)/2) := by
  simp only [run,List.any_eq_true] at ok
  obtain ⟨⟨f,t⟩,mem,ok⟩ := ok
  obtain ⟨f,t,l,j,A,B,C,T,cap,pay,hx,bw,hy,budget⟩ :=
    after_sound len (by omega) (cap_valid mem) ok
  exact ⟨f,t,l,j,A,B,C,T,cap,pay,hx,bw,hy,by omega⟩

end Tests

open Tests

/-- Every admissible finite tuple either has a separately checked key
or gets a concrete payment bound. The first occurrence of the total
number of fours in the tests is in the final budget. -/
theorem screen_pay {keys : List (Nat × Nat × Nat × Nat)}
    {s : List Nat} {N x b y w d : Nat}
    (check : Screened keys) (lo : 2 ≤ N) (hi : N+b+2*y ≤ 106)
    (size : 32 ≤ N+2*x+b+2*y) (lim : x ≤ N+y+1)
    (pair : N=2 → x≤y+1) (noSym : N=3 → y=0 → b≠0)
    (res : d ≤ y+(if N=2 then 1 else 0)-x)
    (fw : w ≤ b) (small : N≤4 → w=b)
    (len : s.length ≤ payLimit N w d)
    (vol : s.sum+d+(if N=2 then 1 else 0)=3*x+w+y) :
    (N,x,b,y) ∈ keys ∨
    ∃ f t l j A B C T, ApexPay d f t ∧ Coins s A B C T ∧ A+2*l=2*x ∧ B≤w ∧
      C+2*j+2*f=2*y ∧ t+T+lowFee l j+fourFee (w-B) ≤ (N+2*x+b+2*y-4)/2 := by
  simp only [Screened,scan,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,decide_eq_true_eq] at check
  have atN := check (N-2) (by omega)
  rw [show N-2+2=N by omega] at atN
  have atX := atN y (by omega) x (by omega)
  have atD := atX.resolve_left (by omega)
  have atW := atD d (by omega) w (by omega)
  simp only [row,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,List.contains_iff_mem] at atW
  let left := max w (32-(N+2*x+2*y))
  let right := if N≤4 then w else 106-N-2*y
  have lb : left ≤ b := by unfold left; omega
  have ub : b ≤ right := by unfold right; split <;> omega
  rcases atW with (excluded | success) | every
  · unfold left at lb
    unfold right at ub
    omega
  · exact .inr (run_sound len vol lb success)
  · have own := every (b-left) (show b-left < right+1-left by omega)
    change run N x w y d (left+(b-left)) = true ∨ (N,x,left+(b-left),y) ∈ keys at own
    rw [Nat.add_sub_of_le lb] at own
    exact own.elim (fun ok => .inr (run_sound len vol (Nat.le_refl _) ok)) Or.inl

end HalfBound

