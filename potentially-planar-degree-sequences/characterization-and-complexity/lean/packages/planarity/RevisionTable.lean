import StackedTableResult
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MeanInequalities

/-! Proposition 5.1. The metered table already has a cubic bound in the
number of candidate submultisets. We use the degree sum a second time,
charging each factor of the product by its index, to sharpen this bound. -/

namespace Recognition.StackedTable.Revision
open Finset Real Filter Asymptotics

/-- Distinct positive integers cost at least as much as the first positive
integers, both additively and multiplicatively. -/
theorem support_cost (s : Finset ℕ) (pos : ∀ a ∈ s, 0 < a) :
    s.card.factorial ≤ ∏ x ∈ s, x ∧
    s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s top ih =>
    have na : a ∉ s := fun m => (lt_irrefl a) (top a m)
    have ps : ∀ x ∈ s, 0 < x := fun x h => pos x (mem_insert_of_mem h)
    have pa := pos a (mem_insert_self _ _)
    have bound := card_le_card (show s ⊆ Ico 1 a from
      fun x h => mem_Ico.mpr ⟨ps x h, top x h⟩)
    rw [Nat.card_Ico] at bound
    obtain ⟨p,b⟩ := ih ps
    rw [card_insert_of_notMem na, Nat.factorial_succ, prod_insert na, sum_insert na]
    exact ⟨Nat.mul_le_mul (by omega) p, by nlinarith [show s.card + 1 ≤ a by omega]⟩

theorem weighted_volume (ds : List ℕ) (mass : ds.sum ≤ 6 * ds.length) :
    (∑ d ∈ ds.toFinset, d) ≤ 6 * ds.length ∧
    (∑ d ∈ ds.toFinset, d * (ds.count d + 1)) ≤ 12 * ds.length := by
  have sum : (∑ d ∈ ds.toFinset, d * ds.count d) = ds.sum := by
    simpa only [smul_eq_mul, mul_comm] using (Finset.sum_list_count ds).symm
  have h : (∑ d ∈ ds.toFinset, d) ≤ 6 * ds.length := by
    refine le_trans ?_ (sum.le.trans mass)
    exact sum_le_sum fun d m =>
      Nat.le_mul_of_pos_right _ (List.count_pos_iff.mpr (List.mem_toFinset.mp m))
  refine ⟨h, ?_⟩
  simp only [mul_add, mul_one, sum_add_distrib, sum]
  omega

/-- AM-GM in a form where we only need an upper bound on the sum. -/
theorem amgm (s : Finset ℕ) (u : ℕ → ℝ) (b : ℝ)
    (up : ∀ i ∈ s, 0 < u i) (bp : 0 < b) (tot : ∑ i ∈ s, u i ≤ s.card * b) :
    ∏ i ∈ s, u i ≤ b ^ s.card := by
  have pp : 0 < ∏ i ∈ s, u i := prod_pos up
  have h : ∑ i ∈ s, log (u i / b) ≤ 0 := by
    apply le_trans (sum_le_sum fun i h => Real.log_le_sub_one_of_pos (div_pos (up i h) bp))
    rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one]
    exact sub_nonpos.mpr ((div_le_iff₀ bp).mpr tot)
  rw [← Real.log_prod (fun i m => (div_pos (up i m) bp).ne'),
      prod_div_distrib, prod_const] at h
  exact (div_le_one (pow_pos bp _)).mp
    ((Real.log_nonpos_iff (div_pos pp (pow_pos bp _)).le).mp h)

theorem factorial (j : ℕ) : ((j : ℝ) / exp 1)^j ≤ j.factorial := by
  rw [div_pow, Real.exp_one_pow, div_le_iff₀ (exp_pos _), mul_comm]
  exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j : (0:ℝ) < j.factorial)).mp
    (Real.pow_div_factorial_le_exp j (by positivity) j)

/-- Both estimates in the display in the proof of Proposition 5.1. -/
theorem amgm_bound (ds : List ℕ) (check : checks ds = true) :
    let n := ds.length
    let j := ds.toFinset.card
    (profileCount ds : ℝ) ≤ ((12 * n : ℝ) / j)^j / j.factorial ∧
    ((12 * n : ℝ) / j)^j / j.factorial ≤ (12 * exp 1 * n / (j:ℝ)^2)^j ∧
    j * (j + 1) ≤ 12 * n := by
  dsimp only
  obtain ⟨ge,mass,degs⟩ := (checks_spec ds).mp check
  have hp : ∀ x ∈ ds.toFinset, 0 < x := by
    intro x m
    exact lt_of_lt_of_le (by decide : 0 < 3) (degs x (List.mem_toFinset.mp m)).1
  have ne : ds.toFinset.Nonempty := by
    cases ds with
    | nil => simp at ge
    | cons a as => exact ⟨a, by simp⟩
  have jp : (0 : ℝ) < ds.toFinset.card := by exact_mod_cast card_pos.mpr ne
  have np : (0 : ℝ) < ds.length := by exact_mod_cast (show 0 < ds.length by omega)
  have fpos : (0:ℝ) < ds.toFinset.card.factorial := by
    exact_mod_cast Nat.factorial_pos ds.toFinset.card
  obtain ⟨hsum, hw⟩ := weighted_volume ds (by omega)
  obtain ⟨hprod,hs⟩ := support_cost ds.toFinset hp
  refine ⟨?_, ?_, by omega⟩
  · rw [le_div_iff₀ fpos, mul_comm]
    have am := amgm ds.toFinset (fun d => ((d * (ds.count d + 1) : ℕ) : ℝ))
        (12 * ds.length / ds.toFinset.card)
        (fun d m => by exact_mod_cast Nat.mul_pos (hp d m) (Nat.succ_pos (ds.count d)))
        (by positivity) (by rw [mul_div_cancel₀ _ jp.ne']; exact_mod_cast hw)
    refine le_trans ?_ am
    rw [profileCount_product, ← Nat.cast_prod, prod_mul_distrib]
    exact_mod_cast Nat.mul_le_mul_right _ hprod
  · refine le_trans (div_le_div_of_nonneg_left (by positivity)
      (pow_pos (div_pos jp (exp_pos 1)) _) (factorial _)) ?_
    rw [← div_pow]
    apply le_of_eq
    congr 1
    field_simp

private theorem exp_le_four : exp 1 ≤ 4 := by
  have h := Real.add_one_le_exp (-(1/2))
  rw [Real.exp_neg] at h
  have t : exp (1/2) ≤ 2 := by
    have v := (le_inv_comm₀ (show (0:ℝ)< -(1/2)+1 by norm_num) (exp_pos _)).mp h
    norm_num at v
    exact v
  rw [show (1:ℝ) = 1/2 + 1/2 by norm_num, exp_add]
  nlinarith [exp_pos (1/2)]

/-- The extra constant 48 absorbs 12e by Bernoulli's inequality. -/
theorem profile_refined (ds : List ℕ) (check : checks ds = true) :
    let n : ℝ := ds.length
    let j := ds.toFinset.card
    (profileCount ds : ℝ) ≤ (1 + n / (j:ℝ)^2)^(48*j) := by
  dsimp only
  obtain ⟨a,b,_⟩ := amgm_bound ds check
  refine le_trans (a.trans b) ?_
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  let x := ds.length / (ds.toFinset.card:ℝ)^2
  have non : 0 ≤ x := by unfold x; positivity
  have h := one_add_mul_le_pow (show -2 ≤ x by linarith) 48
  have g : (12 * exp 1 * ds.length / (ds.toFinset.card:ℝ)^2) = 12 * exp 1 * x :=
    by rw [mul_div_assoc]
  rw [g]
  apply le_trans _ h
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right exp_le_four non]

/-- An explicit post-input time bound for the executable metered recognizer.
It covers immediate rejection by the preliminary checks as well. -/
theorem run_refined (ds : List ℕ) (hn : 2 ≤ ds.length) :
    let n : ℝ := ds.length
    let j := ds.toFinset.card
    ((run ds).2 : ℝ) ≤ n^59 * (1 + n / (j:ℝ)^2)^(144*j) := by
  let n : ℝ := ds.length
  have ge : 2 ≤ n := by unfold n; exact_mod_cast hn
  have poly : (100000000:ℝ)*(n+2)^16 ≤ n^59 := by
    calc
      _ ≤ (2:ℝ)^27*(n+2)^16 := by gcongr; norm_num
      _ ≤ n^27*(n^2)^16 := by gcongr; nlinarith
      _ = _ := by ring
  dsimp only
  by_cases h : checks ds = true
  · have c : ((run ds).2 : ℝ) ≤ 100000000*(n+2)^16*(profileCount ds:ℝ)^3 :=
      by unfold n; exact_mod_cast cost ds
    refine c.trans (mul_le_mul poly ?_ (by positivity) (by positivity))
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (profileCount ds)) (profile_refined ds h) 3
    rw [← pow_mul,show 48 * ds.toFinset.card * 3 = 144 * ds.toFinset.card by ring] at hpow
    exact hpow
  · have c : ((run ds).2 : ℝ) = 12*(n+2)^3 := by
      simp [run,h,n]
    rw [c]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by
      apply le_add_of_nonneg_right; positivity)))
    refine le_trans ?_ poly
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by linarith) (by decide))
      (by positivity) (by norm_num)

theorem log_cost (ds : List ℕ) (hn : 2 ≤ ds.length) :
    let n : ℝ := ds.length
    let j : ℝ := ds.toFinset.card
    log (run ds).2 ≤ 59 * log n + 144 * (j * log (1 + n / j^2)) := by
  have np : (0 : ℝ) < ds.length := by exact_mod_cast (show 0 < ds.length by omega)
  have hp : (0 : ℝ) < (run ds).2 := by
    suffices 0 < (run ds).2 by exact_mod_cast this
    unfold run
    split <;> simp only <;> positivity
  have h := Real.log_le_log hp (run_refined ds hn)
  rw [Real.log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  push_cast at h
  simpa only [mul_assoc] using h

/-- A uniform comparison, for every real threshold u with e ≤ u ≤ √n/j.
The ratio log t / t decreases to the right of e. -/
theorem exponent_ratio {n j u : ℝ} (hn : 0 < n) (hj : 0 < j) (hu : exp 1 ≤ u)
    (h : j ≤ √n / u) :
    j * log (1 + n / j^2) ≤ 3 * (log u / u) * √n := by
  let t := √n / j
  have up := (exp_pos 1).trans_le hu
  have ut : u ≤ t := (le_div_iff₀ hj).mpr (by simpa [mul_comm] using (le_div_iff₀ up).mp h)
  have tp := up.trans_le ut
  have ge : 2 ≤ t := by linarith [Real.add_one_le_exp 1]
  have uge : 1 ≤ log u := (le_log_iff_exp_le up).mpr hu
  have comp : log t ≤ log u / u * t := by
    have step := Real.log_le_sub_one_of_pos (div_pos tp up)
    rw [Real.log_div tp.ne' up.ne'] at step
    rw [div_mul_eq_mul_div, mul_div_assoc]
    nlinarith [one_le_div up |>.mpr ut]
  have den : n / j^2 = t^2 := by unfold t; rw [div_pow, sq_sqrt hn.le]
  rw [den]
  have pow : 1 + t^2 ≤ t^3 := by
    nlinarith [mul_le_mul_of_nonneg_right ge (sq_nonneg t)]
  have q := Real.log_le_log (by positivity) pow
  rw [Real.log_pow] at q
  norm_num at q
  calc
    _ ≤ j * (3 * (log u / u * t)) := by gcongr; linarith
    _ = _ := by unfold t; field_simp


theorem uniform (ds : List ℕ) (hn : 2 ≤ ds.length)
    {u : ℝ} (hu : exp 1 ≤ u) (h : ds.toFinset.card ≤ √ds.length / u) :
    log (run ds).2 ≤ 59 * log ds.length + 432 * (log u / u) * √ds.length := by
  have np : (0 : ℝ) < ds.length := by exact_mod_cast (show 0 < ds.length by omega)
  have ne : ds.toFinset.Nonempty := by
    cases ds with
    | nil => simp at hn
    | cons a as => exact ⟨a, by simp⟩
  have jp : (0 : ℝ) < ds.toFinset.card := by exact_mod_cast card_pos.mpr ne
  have A := log_cost ds hn
  have B := exponent_ratio np jp hu h
  linarith

/-- The exponent (including the polynomial overhead) is little-o of √n
along every family with j=o(√n). Length need not equal the family index. -/
theorem log_cost_small {α : Type*} {l : Filter α} (d : α → List ℕ)
    (growth : Tendsto (fun i => ((d i).length : ℝ)) l atTop)
    (few : (fun i => ((d i).toFinset.card : ℝ)) =o[l] (fun i => √(d i).length)) :
    (fun i => log (run (d i)).2) =o[l] (fun i => √(d i).length) := by
  apply isLittleO_iff.mpr
  intro c hc
  obtain ⟨u,hu,small⟩ := ((eventually_ge_atTop (exp 1)).and
    (Real.isLittleO_log_id_atTop.bound (show 0 < c/864 by positivity))).exists
  have up := (exp_pos 1).trans_le hu
  have us : log u / u ≤ c/864 := by
    exact (div_le_iff₀ up).mpr ((le_abs_self _).trans
      (by simpa only [id_eq,Real.norm_eq_abs,abs_of_pos up] using small))
  have lift := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp_tendsto growth
  filter_upwards [growth.eventually_ge_atTop 2, few.bound (one_div_pos.mpr up),
    lift.bound (show 0 < c/118 by positivity)] with i ge j p
  have hn : 2 ≤ (d i).length := by exact_mod_cast ge
  simp only [Function.comp_apply, Real.norm_of_nonneg (Real.log_natCast_nonneg _),
    ← sqrt_eq_rpow, Real.norm_of_nonneg (sqrt_nonneg _)] at p
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (sqrt_nonneg _)]
  have le : ((d i).toFinset.card : ℝ) ≤ √(d i).length / u := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sqrt_nonneg _),
      one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using j
  exact (uniform _ hn hu le).trans (by
    linarith [mul_le_mul_of_nonneg_right us (sqrt_nonneg ((d i).length : ℝ))])

/-- The logarithmic special case of Proposition 5.1. -/
theorem log_cost_sparse {α : Type*} {l : Filter α} (d : α → List ℕ)
    (growth : Tendsto (fun i => ((d i).length : ℝ)) l atTop)
    (few : ∀ᶠ i in l, ((d i).toFinset.card : ℝ) ≤ √(d i).length / log (d i).length) :
    (fun i => log (run (d i)).2) =O[l]
      (fun i => √(d i).length * log (log (d i).length) / log (d i).length) := by
  have lift := (isLittleO_log_rpow_rpow_atTop (2:ℝ)
    (show (0:ℝ) < 1/2 by norm_num)).comp_tendsto growth
  apply IsBigO.of_bound 491
  filter_upwards [growth.eventually_ge_atTop 2, (tendsto_log_atTop.comp growth).eventually_ge_atTop
    (exp 1), few, lift.bound (show (0:ℝ) < 1 by norm_num)] with i ge big j p
  have hn : 2 ≤ (d i).length := by exact_mod_cast ge
  have hu : exp 1 ≤ log (d i).length := big
  have up := (exp_pos 1).trans_le hu
  have up' := (le_log_iff_exp_le up).mpr hu
  simp only [Function.comp_apply, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    ← sqrt_eq_rpow, Real.norm_of_nonneg (sqrt_nonneg _), one_mul] at p
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _),
    Real.norm_of_nonneg (div_nonneg
      (mul_nonneg (sqrt_nonneg _) (le_trans zero_le_one up')) up.le)]
  apply (uniform _ hn hu j).trans
  have h : log (d i).length ≤ √(d i).length * log (log (d i).length) / log (d i).length := by
    rw [le_div_iff₀ up, ← sq]
    exact p.trans (le_mul_of_one_le_right (sqrt_nonneg _) up')
  linarith [show 432 * (log (log (d i).length) / log (d i).length) * √(d i).length =
    432 * (√(d i).length * log (log (d i).length) / log (d i).length) by ring]

end Recognition.StackedTable.Revision

#print axioms Recognition.StackedTable.Revision.amgm_bound
#print axioms Recognition.StackedTable.Revision.run_refined
#print axioms Recognition.StackedTable.Revision.log_cost_small
#print axioms Recognition.StackedTable.Revision.log_cost_sparse
