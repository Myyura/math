import RevisionDiskFamilies

namespace Recognition.RevisionDisk
open StackedQuota
local notation "Bag" => Multiset ℕ
open Multiset (replicate)
variable {p r : ℕ}
set_option maxHeartbeats 800000

theorem mem_pool (hr : 0 < r) (p t a : ℕ) :
    a ∈ pool p r t ↔ 10*p+2 ≤ a ∧ a < 10*p+2+4*t := by
  induction t with
  | zero => simp [pool]
  | succ t ih =>
    simp only [pool,Multiset.mem_add,ih,Multiset.mem_replicate]
    omega

theorem code_support (p : ℕ) (hr : 0 < r) :
    (code (pool p r p)).toFinset.card = 8*p := by
  have e : (code (pool p r p)).toFinset =
      (Finset.range (8*p)).image (fun x => 20*p+8+x) := by
    ext x
    simp only [Multiset.mem_toFinset,code,Multiset.mem_add,Multiset.mem_map,
      mem_pool hr,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro (⟨a,ha,e⟩|⟨a,ha,e⟩) <;> exact ⟨x-(20*p+8),by omega,by omega⟩
    · rintro ⟨a,ha,e⟩
      by_cases h : 2*((x-4)/2)+5=x
      · exact Or.inl ⟨(x-4)/2,by omega,h⟩
      · exact Or.inr ⟨(x-4)/2,by omega,by omega⟩
  rw [e, Finset.card_image_of_injective _ (by intro x y h; exact Nat.add_left_cancel h),
      Finset.card_range]

theorem support_bounds (p : ℕ) (hr : 0 < r) :
    8*p ≤ (target p r).toFinset.card ∧ (target p r).toFinset.card ≤ 8*p+7 := by
  let s := seam (quota (2*r*p)) (quota (2*r*p))
  let c := code (pool p r p)
  let f := fixed p r
  have fs : f.toFinset ⊆ ({6,9,3,4} : Finset ℕ) := by
    intro x hx
    simp only [f,fixed,common,Multiset.mem_toFinset,Multiset.mem_add,
      Multiset.mem_replicate] at hx
    simp
    omega
  have fc : f.toFinset.card ≤ 4 := (Finset.card_le_card fs).trans (by decide)
  have sc : s.toFinset.card ≤ 3 := s.toFinset_card_le.trans (by simp [s,seam])
  have cc : c.toFinset.card = 8*p := code_support p hr
  change 8*p ≤ (s+(f+f+c)).toFinset.card ∧ (s+(f+f+c)).toFinset.card ≤ 8*p+7
  simp only [Multiset.toFinset_add,Finset.union_idempotent]
  constructor
  · rw [←cc]
    apply Finset.card_le_card
    intro x hx; simp [hx]
  · have a := Finset.card_union_le s.toFinset (f.toFinset ∪ c.toFinset)
    have b := Finset.card_union_le f.toFinset c.toFinset
    omega

/-- A fully discrete exponent estimate. If M is the number of rows, this
says 30 log M ≥ j log(1 + n/j²), with the denominator cleared. -/
theorem table_exponent (hp : 0 < p) (hr : 0 < r) :
    let n := (target p r).card
    let j := (target p r).toFinset.card
    (j^2+n)^j ≤ (StackedTable.table (target p r) (n-4)).rows.length^30 * (j^2)^j := by
  intro n j
  have h := support_bounds p hr
  change 8*p ≤ j ∧ j ≤ 8*p+7 at h
  have size : n ≤ 127*r*p^2 := by
    have c := target_size p r
    have H := Nat.le_mul_of_pos_right (28*r*p) hp
    have hrp := Nat.mul_pos (Nat.mul_pos hr hp) hp
    change (target p r).card ≤ _
    rw [c]
    calc
      _ ≤ 96*r*p^2 + 28*r*p*p + 3*(r*p*p) := by omega
      _ = _ := by ring
  have ratio : n ≤ 2*r*j^2 := by
    calc
      _ ≤ 127*r*p^2 := size
      _ ≤ 128*r*p^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = 2*r*(8*p)^2 := by ring
      _ ≤ 2*r*j^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.1 2)
  have upper : j^2+n ≤ (r+1)^2*j^2 := by
    rw [show (r+1)^2*j^2 = j^2 + 2*r*j^2 + r^2*j^2 by ring]
    omega
  refine (Nat.pow_le_pow_left upper j).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_right
  calc
    _ = (r+1)^(2*j) := (pow_mul ..).symm
    _ ≤ (r+1)^(p*30) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((r+1)^p)^30 := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left (table_lower hp hr) _

theorem sqrt_lower (hp : 0 < p) :
    let n := (target p 1).card
    p ≤ n ∧ 2^(Nat.sqrt n/12) ≤ (StackedTable.table (target p 1) (n-4)).rows.length := by
  intro n
  have c : n = 96*p^2+28*p+3 := by unfold n; rw [target_size]
  have small : Nat.sqrt n ≤ 12*p := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_lt_of_lt h h
    have H := Nat.sqrt_le n
    rw [show 12*p*(12*p) = 144*p^2 by ring] at hh
    have hp2 := Nat.le_mul_of_pos_right p hp
    rw [←sq] at hp2
    omega
  constructor
  · omega
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : Nat.sqrt n/12 ≤ p)).trans
      (table_lower hp (by decide : 0 < 1))
end Recognition.RevisionDisk
