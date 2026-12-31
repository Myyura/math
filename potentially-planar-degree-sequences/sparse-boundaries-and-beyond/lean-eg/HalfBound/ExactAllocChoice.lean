import HalfBound.ExactAlloc
import HalfBound.ExactAllocCentres

namespace HalfBound.ExactAlloc
open Multiset SparseBoundary
set_option maxHeartbeats 3000000

theorem centre_choice {p x b y α : ℕ} {r : List ℕ}
    (hp : 223 ≤ p) (hx : 106 ≤ x) (hα : α ≤ 1)
    (len : 3 ≤ r.length) (narrow : r.length + α + b + 2*y ≤ 5)
    (ord : p = r.length + α + b + 2*y + 2*x)
    (lo : ∀ v ∈ r, 5 ≤ v ∧ v < p)
    (sort : r.Pairwise (· ≥ ·))
    (vol : r.sum + 12 = 6*r.length + 6*x + 3*α + 2*b + 2*y) :
    (r = [p-1,p-1,p-1] ∧ b=0 ∧ y=0) ∨
    (r = [p-1,p-1,p-2] ∧ b=1 ∧ y=0 ∧ α=1) ∨
    (Centres (r : Multiset ℕ) α (3*(x-1)+b+y) ∧ x-1 < (p-4)/2) := by
  match r with
  | [] | [_] | [_,_] => simp at len
  | [a,u,c] =>
    obtain ⟨a5,ap⟩ := lo a (by simp)
    obtain ⟨u5,up⟩ := lo u (by simp)
    obtain ⟨c5,cp⟩ := lo c (by simp)
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at vol ord narrow
    simp [List.pairwise_cons] at sort
    by_cases empty : b+2*y=0
    · left
      simp
      omega
    right
    by_cases odd : α=1
    · left
      simp
      omega
    right
    have h : α=0 := by omega
    subst α
    exact ⟨three_centres (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), by omega⟩
  | [a,u,c,d] =>
    obtain ⟨a5,ap⟩ := lo a (by simp)
    obtain ⟨u5,up⟩ := lo u (by simp)
    obtain ⟨c5,cp⟩ := lo c (by simp)
    obtain ⟨d5,dp⟩ := lo d (by simp)
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at vol ord narrow
    simp [List.pairwise_cons] at sort
    refine .inr (.inr ⟨?_,by omega⟩)
    rcases show α=0 ∨ α=1 by omega with rfl|rfl
    · exact four_centres (by omega) a5 u5 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    · exact seven_centres (by omega) (by omega) u5 c5 d5
        (by omega) (by omega) (by omega) (by omega)
  | [a,u,c,d,e] =>
    obtain ⟨a5,ap⟩ := lo a (by simp)
    obtain ⟨u5,up⟩ := lo u (by simp)
    obtain ⟨c5,cp⟩ := lo c (by simp)
    obtain ⟨d5,dp⟩ := lo d (by simp)
    obtain ⟨e5,ep⟩ := lo e (by simp)
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at vol ord narrow
    simp [List.pairwise_cons] at sort
    have h : α=0 := by omega
    subst α
    refine .inr (.inr ⟨?_,by omega⟩)
    exact five_centres (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
  | _::_::_::_::_::_::_ => simp at narrow; omega

end HalfBound.ExactAlloc

