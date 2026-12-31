import PlanarDegreeSequences.Budget

/-!
# Subdivision repair and the one-pass lower bound

All statements use the labelled finite graph predicates of SparseBoundary.
For the lower bound, even an unrestricted deterministic computation before
and after the state cut (immediately following entry two) suffices.
-/

namespace SparseBoundary.StreamLower

open PlanarDegreeSequences.Budget

section Repair

private theorem nonempty_positive {d : List Nat} (ne : d ≠ []) (pos : ∀ x ∈ d, 1 ≤ x) :
    ∃ x ∈ d, 0 < x := by
  cases d with
  | nil => contradiction
  | cons x xs => exact ⟨x, by simp, pos x (by simp)⟩

/-- At the second boundary one extra two fails exactly for the five fours.
The construction uses a subdivision to prove graphicality only. -/
theorem repair_iff {d : List Nat} (ne : d ≠ []) (pos : ∀ x ∈ d, 1 ≤ x)
    (gr : Graphic d) (vol : d.sum + 2 * d.count 1 = 4 * d.length) :
    Planaric (2 :: d) ↔ ¬ d.Perm [4,4,4,4,4] := by
  have gr' : Graphic (2 :: d) := graphic_add_twos gr (nonempty_positive ne pos) 1
  have pos' : ∀ x ∈ 2 :: d, 1 ≤ x := by simpa using pos
  have vol' : (2 :: d).sum + 2 + 2 * (2 :: d).count 1 ≤ 4 * (2 :: d).length := by
    simp; omega
  rw [first_boundary _ (by simp) pos' gr' vol']
  have move : lowerException.Perm [2,4,4,4,4,4] :=
    List.perm_middle (l₁ := [4,4,4,4,4]) (l₂ := [])
  exact not_congr ⟨fun h => (h.trans move).cons_inv, fun h => (h.cons 2).trans move.symm⟩

/-- Two extra twos always suffice on this layer, in any input order. -/
theorem two_twos_suffice {d : List Nat} (ne : d ≠ []) (pos : ∀ x ∈ d, 1 ≤ x)
    (gr : Graphic d) (vol : d.sum + 2 * d.count 1 = 4 * d.length) :
    Planaric (2 :: 2 :: d) := by
  have gr' : Graphic (2 :: 2 :: d) := graphic_add_twos gr (nonempty_positive ne pos) 2
  have pos' : ∀ x ∈ 2 :: 2 :: d, 1 ≤ x := by simpa using pos
  have vol' : (2 :: 2 :: d).sum + 2 + 2 * (2 :: 2 :: d).count 1 ≤ 4 * (2 :: 2 :: d).length := by
    simp; omega
  apply (first_boundary _ (by simp) pos' gr' vol').mpr
  intro perm
  have eq := perm.count_eq 2
  simp [lowerException] at eq

/-- Corollary 2.1, including minimality of the repair. The input itself may
already have twos and leaves. The zero here counts *new* leaves. -/
theorem repair_minimum {d : List Nat} (pos : ∀ x ∈ d, 1 ≤ x) (gr : Graphic d)
    (vol : d.sum + 2 * d.count 1 = 4 * d.length) (no : ¬ Planaric d) :
    IsMinimum d 0 (if d.Perm [4,4,4,4,4] then 2 else 1) := by
  have ne : d ≠ [] := by
    rintro rfl
    exact no (planaric_of_small_core gr (by decide) (by decide))
  have iff1 := repair_iff ne pos gr vol
  have yes2 := two_twos_suffice ne pos gr vol
  split
  · next p =>
    refine ⟨by simpa [Feasible, List.replicate_succ] using yes2, ?_⟩
    rintro (_|_|t) hs
    · exact (no (by simpa [Feasible] using hs)).elim
    · exact ((iff1.mp (by simpa [Feasible] using hs)) p).elim
    · omega
  · next np =>
    refine ⟨by simpa [Feasible] using iff1.mpr np, ?_⟩
    rintro (_|t) hs
    · exact (no (by simpa [Feasible] using hs)).elim
    · omega

end Repair

/-- Every input in the promise is graphic, sorted and has no zeros or ones. -/
def Promise (n : Nat) (d : List Nat) : Prop :=
  d.length = n ∧ d.Pairwise (· ≥ ·) ∧ (∀ x ∈ d, 2 ≤ x) ∧
    Graphic d ∧ d.sum ≤ 4 * n

/-- The two entries seen when we count internal states. -/
def front (t i : Nat) := [t+4, 4+2*i]

/-- A suffix which tests the value encoded in the prefix. -/
def back (t k : Nat) := [4+t-2*k, 4, 4] ++ List.replicate t 2

def sample (t i k : Nat) := front t i ++ back t k

private theorem description (t i k : Nat) :
    sample t i k = [t+4,4+2*i,4+t-2*k,4,4] ++ List.replicate t 2 := rfl

private theorem sorted {t i k : Nat} (lo : t ≤ 4*i) (ik : i ≤ k) (hi : 2*k ≤ t) :
    (sample t i k).Pairwise (· ≥ ·) := by
  rw [description]
  apply List.pairwise_append.mpr
  refine ⟨by simp [List.pairwise_cons]; omega, by simp, ?_⟩
  intro x hx y hy
  have := List.eq_of_mem_replicate hy
  simp at hx
  omega

/-- Check the first four Erdős–Gallai cuts directly. From cut five on,
the remaining degrees are two and the clique term suffices for the core. -/
private theorem sample_graphic {t i k : Nat} (lo : t ≤ 4*i) (ik : i ≤ k)
    (hi : 2*k ≤ t) : Graphic (sample t i k) := by
  apply ErdosGallai.graphic_of_eg (sorted lo ik hi)
  rw [description]
  constructor
  · simp; omega
  intro j hj
  by_cases small : j < 5
  · have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · have five : [t+4,4+2*i,4+t-2*k,4,4].length ≤ j := by simp; omega
    have mul := Nat.mul_le_mul_left j (show 4 ≤ j-1 by omega)
    simp at hj
    simp only [List.take_append, List.drop_append,
      List.take_of_length_le five, List.drop_of_length_le five, List.nil_append,
      List.take_replicate, List.drop_replicate, List.sum_append, List.map_replicate,
      List.sum_replicate_nat]
    simp [Nat.min_eq_right (show 2≤j by omega), Nat.min_eq_left (show j-5≤t by omega)]
    omega

theorem sample_promise {t i k : Nat} (lo : t ≤ 4*i) (ik : i ≤ k)
    (hi : 2*k ≤ t) : Promise (t+5) (sample t i k) := by
  refine ⟨by simp [description], sorted lo ik hi, ?_, sample_graphic lo ik hi, ?_⟩
  · intro x hx; simp [description, List.mem_replicate] at hx; omega
  · simp [description]; omega

theorem sample_iff {t i k : Nat} (ht : 2 ≤ t) (lo : t ≤ 4*i) (ik : i ≤ k)
    (hi : 2*k ≤ t) : Planaric (sample t i k) ↔ i < k := by
  obtain ⟨len,_,minimum,gr,_⟩ := sample_promise lo ik hi
  have ne : sample t i k ≠ [] := by intro eq; simp [eq] at len
  have pos : ∀ x ∈ sample t i k, 1 ≤ x := fun x hx => Nat.le_trans (by decide) (minimum x hx)
  have ones : (sample t i k).count 1 = 0 :=
    List.count_eq_zero.mpr (fun hx => by have := minimum 1 hx; omega)
  have vol : (sample t i k).sum + 2*(k-i) = 4*(t+5) := by simp [description]; omega
  constructor
  · intro hp
    by_contra bad
    have boundary : (sample t i k).sum + 2*(sample t i k).count 1 =
        4*(sample t i k).length := by omega
    apply (second_boundary_invariant _ ne pos gr boundary).mpr _ hp
    left
    simp [highCount, description, List.countP_replicate,
      show 3 ≤ t+4 by omega, show 3 ≤ 4+2*i by omega, show 3 ≤ 4+t-2*k by omega]
  · intro lt
    apply (first_boundary _ ne pos gr (by omega)).mpr
    intro e
    have := e.length_eq
    simp [lowerException,len] at this
    omega


section Cut

variable {Q : Type*}

/-- A deterministic procedure, for the fixed length n, can send only
its state after two entries to the suffix computation. The latter can
use n and the entire suffix. Neither side receives a sum oracle. -/
def ExactAtCut (n : Nat) (pre : List Nat → Q) (post : Q → List Nat → Bool) : Prop :=
  ∀ a b : List Nat, a.length = 2 → Promise n (a ++ b) →
    (post (pre a) b = true ↔ Planaric (a ++ b))

/-- Only charge for states reached at this cut on the promised inputs. -/
def Reached (n : Nat) (pre : List Nat → Q) (q : Q) : Prop :=
  ∃ a b : List Nat, a.length = 2 ∧ Promise n (a ++ b) ∧ pre a = q

def FitsBits (n : Nat) (pre : List Nat → Q) (bits : Nat) : Prop :=
  ∃ code : Q → Fin (2 ^ bits), ∀ x y, Reached n pre x → Reached n pre y →
    code x = code y → x = y

/-- For each pair of prefixes, the suffix for the larger one is legal
after either, and the two completed lists have opposite answers. -/
theorem separate {t i k : Nat} {pre : List Nat → Q} {post : Q → List Nat → Bool}
    (exactCut : ExactAtCut (t+5) pre post) (ht : 2 ≤ t) (lo : t ≤ 4*i) (ik : i < k)
    (hi : 2*k ≤ t) : pre (front t i) ≠ pre (front t k) := by
  have lo' : t ≤ 4*k := by omega
  have u := exactCut (front t i) (back t k) rfl (sample_promise lo ik.le hi)
  have v := exactCut (front t k) (back t k) rfl (sample_promise lo' le_rfl hi)
  have yes := u.mpr ((sample_iff ht lo ik.le hi).mpr ik)
  intro eq
  rw [eq] at yes
  exact (Nat.lt_irrefl k) ((sample_iff ht lo' le_rfl hi).mp (v.mp yes))

/-- Number of integers in [ceil(t/4), floor(t/2)]. -/
def width (t : Nat) := t / 2 + 1 - (t+3) / 4

def index (t : Nat) (x : Fin (width t)) := (t+3) / 4 + x.val

/-- A family of explicitly reachable, pairwise distinct states. -/
theorem reachable_states {t : Nat} {pre : List Nat → Q} {post : Q → List Nat → Bool}
    (exactCut : ExactAtCut (t+5) pre post) (ht : 2 ≤ t) :
    ∃ f : Fin (width t) → Q, Function.Injective f ∧ ∀ x, Reached (t+5) pre (f x) := by
  have low (x : Fin (width t)) : t ≤ 4 * index t x := by unfold index; omega
  have high (x : Fin (width t)) : 2 * index t x ≤ t := by
    have := x.isLt
    unfold width at this
    unfold index
    omega
  refine ⟨fun x => pre (front t (index t x)), ?_, ?_⟩
  · intro x y eq
    rcases lt_trichotomy (index t x) (index t y) with lt|same|gt
    · exact (separate exactCut ht (low x) lt (high y) eq).elim
    · apply Fin.ext; unfold index at same; omega
    · exact (separate exactCut ht (low y) gt (high x) eq.symm).elim
  · exact fun x => ⟨front t (index t x), back t (index t x), rfl,
      sample_promise (low x) le_rfl (high x), rfl⟩

/-- A fixed b-bit code on reachable states must have room for all prefixes. -/
theorem state_count {t b : Nat} {pre : List Nat → Q} {post : Q → List Nat → Bool}
    (exactCut : ExactAtCut (t+5) pre post) (ht : 2 ≤ t)
    (fits : FitsBits (t+5) pre b) : width t ≤ 2 ^ b := by
  obtain ⟨f,inj,reach⟩ := reachable_states exactCut ht
  obtain ⟨code,faithful⟩ := fits
  have distinct : Function.Injective (fun i => code (f i)) :=
    fun i j eq => inj (faithful _ _ (reach i) (reach j) eq)
  simpa using Fintype.card_le_of_injective _ distinct

/-- Theorem 3.1, lower bound. Even for a separately chosen encoder and
decoder for each length n, the worst-case working storage at this cut is
at least floor(log₂ n) - 3 bits. -/
theorem logarithmic_bits {n b : Nat} {pre : List Nat → Q} {post : Q → List Nat → Bool}
    (hn : 12 ≤ n) (exactCut : ExactAtCut n pre post) (fits : FitsBits n pre b) :
    n.log2 ≤ b + 3 := by
  obtain ⟨t,rfl⟩ : ∃ t, n = t + 5 := ⟨n-5, by omega⟩
  have card := state_count exactCut (by omega) fits
  have length_bound : t+5 ≤ 8 * width t := by unfold width; omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans (Nat.log2_self_le (by omega))
  rw [Nat.pow_add]
  omega

/-- Specialization to the usual deterministic one-pass fold. This also
allows the state type, initial state and transition to depend on n,
since n is fixed before quantifying over the machine. -/
theorem fold_logarithmic_bits {n : Nat} (hn : 12 ≤ n) (init : Q)
    (step : Q → Nat → Q) (accept : Q → Bool)
    (correct : ∀ d, Promise n d → (accept (d.foldl step init) = true ↔ Planaric d))
    {bits : Nat} (fits : FitsBits n (fun d => d.foldl step init) bits) :
    n.log2 ≤ bits + 3 := by
  apply logarithmic_bits (post := fun q b => accept (b.foldl step q)) hn _ fits
  intro a b _ h
  simpa only [List.foldl_append] using correct _ h

end Cut

end SparseBoundary.StreamLower
