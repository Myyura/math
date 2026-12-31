import RevisionRankRows
import RevisionRankCoefficient
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The full matrix and its uniform upper bound. The index types include all
descending positive blocks with entries at most n-1, even if the block sum
already precludes a nonzero entry. -/
namespace Recognition.RevisionRank
open Listing SparseBoundary Reduction
noncomputable section

def blocks (n a : ℕ) : Finset (List ℕ) :=
  (rows a (n-1) (a*(n-1))).toFinset.filter fun u => ∀ x∈u, 0 < x

abbrev Block (n a : ℕ) := ↥(blocks n a)

theorem blocks_spec {n a : ℕ} {u : List ℕ} :
    u ∈ blocks n a ↔ u.length = a ∧ u.Pairwise (·≥·) ∧ ∀ x∈u, 0 < x ∧ x < n := by
  rw [blocks,Finset.mem_filter,List.mem_toFinset,rows_spec]
  constructor
  · rintro ⟨⟨hlen,desc,_,ub⟩,pos⟩
    exact ⟨hlen,desc,fun x hx => ⟨pos x hx,by have := ub x hx; have := pos x hx; omega⟩⟩
  · rintro ⟨hlen,desc,bounds⟩
    have cap (x) (hx : x∈u) : x ≤ n-1 := by have := bounds x hx; omega
    have h := u.sum_le_length_nsmul _ cap
    rw [smul_eq_mul,hlen] at h
    exact ⟨⟨hlen,desc,h,cap⟩,fun x hx => (bounds x hx).1⟩

variable (F : Type*) [Field F]

def entry (n : ℕ) (d : List ℕ) : F :=
  if d.Pairwise (·≥·) ∧ d.sum = 6*n-12 then
    ((facePolynomial d).coeff (2*n-4) : F)
  else 0

def K (n a : ℕ) : Matrix (Block n a) (Block n (n-a)) F :=
  Matrix.of fun u v => entry F n (u.val ++ v.val)

/-- Pad an active row by zeroes to a partition of length n. Every row
whose sum exceeds the total is represented by the one extra zero row. -/
private def pad {n a : ℕ} (ha : a ≤ n) (u : Block n a) :
    Option ↥(candidates n).toFinset :=
  if h : u.val.sum ≤ 6*n then some ⟨u.val ++ List.replicate (n-a) 0, by
    obtain ⟨len,desc,_⟩ := blocks_spec.mp u.property
    rw [List.mem_toFinset,candidates_spec]
    refine ⟨by simp [len,ha],List.pairwise_append.mpr ⟨desc,?_,?_⟩,by simpa using h⟩
    · exact List.pairwise_replicate.mpr (.inr le_rfl)
    · intro x _ y hy
      rw [(List.mem_replicate.mp hy).2]
      exact Nat.zero_le _⟩
  else none

private def compressed (n a : ℕ) :
    Matrix (Option ↥(candidates n).toFinset) (Block n (n-a)) F :=
  Matrix.of fun o v => match o with
    | none => 0
    | some u => entry F n (u.val.take a ++ v.val)

theorem rank_upper (n a : ℕ) (ha : a ≤ n) :
    (K F n a).rank ≤ 2^(18*(n.sqrt+1)) + 1 := by
  have e : K F n a = (compressed F n a).submatrix (pad ha) id := by
    ext u v
    simp only [K,Matrix.of_apply,Matrix.submatrix_apply,compressed,pad,id_eq]
    by_cases h : u.val.sum ≤ 6*n
    · simp only [dite_eq_left h,List.take_left' (blocks_spec.mp u.property).1]
    · have neq : (u.val ++ v.val).sum ≠ 6*n-12 := by rw [List.sum_append]; omega
      simp only [dite_eq_right h,entry,neq,and_false,ite_false]
  rw [e]
  refine (Matrix.rank_submatrix_le _ _ _).trans ((Matrix.rank_le_card_height _).trans ?_)
  rw [Fintype.card_option,Fintype.card_coe]
  exact Nat.add_le_add_right ((List.toFinset_card_le _).trans (candidate_power _)) _

theorem entry_ne_zero [CharZero F] {n : ℕ} {d : List ℕ} (hl : d.length=n) (hd : Good d) :
    entry F n d ≠ 0 ↔ Planaric d := by
  obtain ⟨desc,valid,_⟩ := hd
  subst n
  have eq : d.sum = 6*d.length-12 := by have := valid.2.1; omega
  rw [entry, ite_eq_left ⟨desc,eq⟩, Int.cast_ne_zero, ←coefficient_pos_iff valid]
  have := coefficient_nonneg d (2*d.length-4)
  omega

/-- When the diagonal entries are positive integers, the characteristic
zero hypothesis ensures that none vanish after base change. -/
theorem rank_equality {ι : Type*} [Fintype ι] (M : Matrix ι ι F)
    (pattern : ∀ i j, M i j ≠ 0 ↔ i=j) : M.rank = Fintype.card ι := by
  classical
  let w (i : ι) := M i i
  have eq : M = Matrix.diagonal w := by
    ext i j
    by_cases h : i=j
    · subst j; simp [w]
    · have zero := not_not.mp (mt (pattern i j).mp h)
      simp [h,zero]
  rw [eq,Matrix.rank_diagonal,Fintype.card_subtype,
    Finset.filter_true_of_mem (fun i _ => show w i ≠ 0 from (pattern i i).mpr rfl),
    Finset.card_univ]

end
end Recognition.RevisionRank
