import Filters
import PayChain
import Apex
import Mixed
import Mathlib.Tactic.SplitIfs

namespace HalfBound.Strict
set_option maxHeartbeats 3000000

def Plan (s : List ℕ) (x w y d G : ℕ) : Prop :=
  ∃ f t j B C u, ExtPay d f t ∧ Coins s (2*x) B C u ∧
    B≤w ∧ C+2*j+2*f=2*y ∧
    t+u+(if j%6=0 then 0 else 1)+(if B<w then 1 else 0) ≤ G+j/6

private theorem cap_valid {d y f t : Nat} (mem : (f,t) ∈ apexOptions d y) :
    ExtPay d f t := by
  rcases List.mem_append.mp mem with h|h
  · obtain ⟨s,hs,eq⟩ := List.mem_map.mp h
    rw [List.mem_range] at hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact .inr ⟨s,by omega,rfl,rfl⟩
  · split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact .inl (.inr (.inl ⟨by omega,rfl,rfl⟩))
    · contradiction

theorem sound {s : List ℕ} {N x b y w d : ℕ}
    (len : s.length ≤ payLimit N w d)
    (vol : s.sum+d+(if N=2 then 1 else 0)=3*x+w+y)
    (ok : test N x w y d b = true) : Plan s x w y d ((N+2*x+b+2*y-6)/2) := by
  let m := payLimit N w d
  let G := (N+2*x+b+2*y-6)/2
  simp only [test,List.any_eq_true] at ok
  obtain ⟨⟨f,t⟩,mem,ok⟩ := ok
  have cap := cap_valid mem
  change attempt m _ x w y G (f,t) = true at ok
  simp only [attempt,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.mem_range] at ok
  obtain ⟨fy,q,bound,⟨avail,enough⟩,ok⟩ := ok
  let V := 3*x+w+y-d-(if N=2 then 1 else 0)-4*q
  let j := y-f-5*q
  have pay : s.sum=V+4*q := by unfold V; omega
  have cj : j+f+5*q=y := by unfold j; omega
  obtain ⟨l,ll,vl,lift⟩ := pay_ico (V:=V) (q:=q) len pay enough
  let r := min (w/2) (V/2-x)
  change rates m V x w j t G = true at ok
  simp only [rates,decide_eq_true_eq,Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨room,ok⟩ := ok
  unfold Plan
  rcases ok with (one | ⟨pairs,two⟩) | ⟨pos,full,avail,three⟩
  · change t+(V-x-min (x+r) (payPairs V m))+(if 2*r<w then 1 else 0)+
        (if x+r=0 then (if j%6=0 then 0 else 1) else 0) ≤ G+j/6 at one
    by_cases z : x+r=0
    · obtain ⟨u,c,fee⟩ := pay_two ll vl room
      refine ⟨f,t,j,0,_,u,cap,lift _ _ _ _ c,by omega,by omega,?_⟩
      rw [ite_eq_left z,show r=0 by omega] at one
      simp only [Nat.add_zero, Nat.mul_zero] at one
      rw [Nat.add_right_comm] at one
      exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left fee _) _) _) one
    · obtain ⟨u,c,fee⟩ := pay_chain (a:=x) (b:=r) (j:=j%6) ll vl
        (by unfold r; omega) (by omega)
      refine ⟨f,t,6*(j/6),2*r,_,u,cap,lift _ _ _ _ c,by unfold r; omega,by omega,?_⟩
      rw [ite_eq_right z] at one
      rw [ite_eq_left (show 6*(j/6)%6=0 by omega)]
      rw [Nat.add_zero, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
      exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left fee _) _) one
  · obtain ⟨B,u,c,bw,left,fee⟩ := pay_three ll vl room pairs w
    refine ⟨f,t,j,B,_,u,cap,lift _ _ _ _ c,bw,by omega,?_⟩
    change w-B ≤ w+2*x+m-V at left
    split_ifs at two ⊢ <;> omega
  · let k := min j ((V+1-2*x-w-m)/2)
    have fit : 2*(x+k)+w+m ≤ V+1 := by unfold k; omega
    have c := mixed ll vl pos full fit
    refine ⟨f,t,j-k,w,_,_,cap,lift _ _ _ _ c,le_rfl,?_,?_⟩
    · have := Nat.min_le_left j ((V+1-2*x-w-m)/2)
      unfold k; omega
    · rw [ite_eq_right (Nat.lt_irrefl w),Nat.add_zero]
      exact three

#print axioms sound
end HalfBound.Strict
