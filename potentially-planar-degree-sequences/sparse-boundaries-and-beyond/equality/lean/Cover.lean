import StrictRuntime
import HalfBound.ExactGroups
import Seeds

/- The traversal proof adapts the weak-bound proofs in ExactStream and
ExactGroups. Only actual graph witnesses or the 27 proved seeds pass. -/
namespace HalfBound.Strict
open SparseBoundary HalfBound.StackCert PlanarDegreeSequences.Spectrum
set_option maxHeartbeats 3000000

theorem accepted {h : List ℕ} {ss : List (List ℕ)} {c : Code}
    (cert : ∀ g ∈ ss, ∃ t ≤ (g.length-6)/2, Planaric (g ++ List.replicate t 2))
    (ok : strictOK ss h c = true) :
    ∃ t ≤ (h.length-6)/2, Planaric (h ++ List.replicate t 2) := by
  simp only [strictOK,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with ⟨cost,perm⟩ | mem
  · exact ⟨c.result.cost, of_decide_eq_true cost,
      (planaric_perm ((List.isPerm_iff.mp perm).append_right _)).mp (replay c)⟩
  · exact cert h (by simpa using mem)

private theorem visit {α : Type} {f : ℕ → α → Option ℕ} {xs : List α} {i j : ℕ}
    (ok : xs.foldlM f i = some j) :
    ∀ x ∈ xs, ∃ a b, f a x = some b := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases e : f i x with
    | none => simp [e] at ok
    | some t =>
      rw [e] at ok
      intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · exact ⟨i,t,e⟩
      · exact ih ok a mem

theorem visitLow_sound {read : ℕ → ℕ × Code} {ss : List (List ℕ)}
    {h rev : List ℕ} {n s cap i j : ℕ}
    (ok : visitLow read ss n s cap rev i = some j)
    (mem : h ∈ enumerate n s cap) (ne : exempt (rev.reverse ++ h) = false) :
    ∃ c, strictOK ss (rev.reverse ++ h) c = true := by
  induction n generalizing h rev s cap i j with
  | zero =>
    rw [enumerate] at mem
    split at mem
    · rename_i hs
      have hh : h = [] := by simpa using mem
      subst h
      simp only [List.append_nil] at ne ⊢
      have hn := ne
      rw [visitLow]
        at ok
      simp only [hs,ite_true,hn,Bool.false_eq_true,ite_false] at ok
      cases e : read i with
      | mk t c =>
        refine ⟨c,?_⟩
        by_cases pass : strictOK ss rev.reverse c = true
        · exact pass
        · simp [e,pass] at ok
    · simp at mem
  | succ n ih =>
    rw [enumerate,List.mem_flatMap] at mem
    obtain ⟨k,hk,hs⟩ := mem
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    rw [visitLow] at ok
    obtain ⟨a,b,step⟩ := visit ok k hk
    have ans := ih step ht
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at ans
    exact ans ne

private theorem high_bounds (d : List ℕ) (cap : ℕ) (lo : ∀ x ∈ d, 6 ≤ x)
    (hi : ∀ x ∈ d, x ≤ cap) :
    6*d.length ≤ d.sum ∧ d.sum ≤ cap*d.length := by
  induction d with
  | nil => simp
  | cons x d ih =>
    have h := ih (fun _ hx => lo _ (List.mem_cons_of_mem _ hx))
      (fun _ hx => hi _ (List.mem_cons_of_mem _ hx))
    have := lo x (by simp)
    have := hi x (by simp)
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

theorem visitHigh_sound {read : ℕ → ℕ × Code} {tail rev h : List ℕ}
    {n s cap i j : ℕ} (ok : visitHigh read tail n s cap rev i = some j)
    (len : h.length=n) (sum : h.sum=s) (low : ∀ x ∈ h, 6 ≤ x)
    (high : ∀ x ∈ h, x ≤ cap) (order : h.Pairwise (· ≥ ·)) :
    ∃ c, strictOK [] (rev.reverse ++ h ++ tail) c = true := by
  induction h generalizing n s cap rev i j with
  | nil =>
    subst n s
    simp only [List.length_nil,List.sum_nil,visitHigh,ite_true] at ok
    rw [List.append_nil]
    cases e : read i with
    | mk t c =>
      refine ⟨c,?_⟩
      by_cases pass : strictOK [] (rev.reverse ++ tail) c = true
      · exact pass
      · simp [e,pass] at ok
  | cons d xs ih =>
    subst n
    simp only [List.length_cons,visitHigh] at ok
    have dl := low d (by simp)
    have du := high d (by simp)
    have lo : ∀ x ∈ xs, 6 ≤ x := fun _ hx => low _ (List.mem_cons_of_mem _ hx)
    obtain ⟨hi,sorted⟩ := List.pairwise_cons.mp order
    obtain ⟨lb,ub⟩ := high_bounds xs d lo hi
    rw [List.sum_cons] at sum
    have avg : (s+xs.length)/(xs.length+1) ≤ d := by
      rw [Nat.div_le_iff_le_mul (by omega),Nat.mul_succ]
      omega
    let upper := min cap (s-6*xs.length)
    let lower := max 6 ((s+xs.length)/(xs.length+1))
    have rng : d ≤ upper ∧ lower ≤ d := by unfold upper lower; omega
    have ix : upper-d ∈ List.range (upper+1-lower) := List.mem_range.mpr (by omega)
    obtain ⟨a,b,step⟩ := visit ok (upper-d) ix
    change visitHigh read tail xs.length (s-(upper-(upper-d))) (upper-(upper-d))
      ((upper-(upper-d))::rev) a = some b at step
    rw [show upper-(upper-d)=d by omega] at step
    have ans := ih step rfl (by omega) lo hi sorted
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ans

private theorem parity_mem (a c : ℕ) : (a%2,c%2) ∈ parities := by
  simp only [parities,List.mem_cons,Prod.mk.injEq,List.not_mem_nil]
  omega

private theorem select {buf : ByteArray} {h : List ℕ} {i j : ℕ}
    (ok : strictGroup buf i (keyOf h) = some j)
    (counts : h.count 3+h.count 4+h.count 5 ≤ h.length) :
    ∃ a b, strictFamily buf h.length (h.count 3) (h.count 4) (h.count 5) a = some b := by
  simp only [strictGroup,keyOf] at ok
  obtain ⟨a,b,step⟩ := visit ok _ (parity_mem (h.count 3) (h.count 5))
  refine ⟨a,b,?_⟩
  simp only at step
  rw [show h.length-h.count 4-2*(h.count 3/2)-2*(h.count 5/2)+2*(h.count 3/2)+
        h.count 4+2*(h.count 5/2)=h.length by omega,
      Nat.div_add_mod, Nat.div_add_mod] at step
  exact step

def ResidualCovered (keys : List Key) : Prop :=
  ∀ {h : List ℕ}, 8 ≤ h.length → (∀ x ∈ h, 3 ≤ x) → h.sum+12=6*h.length →
    Graphic h → keyOf h ∈ keys → T h ≤ (h.length-6)/2

theorem ResidualCovered.append {a b : List Key} (x : ResidualCovered a) (y : ResidualCovered b) :
    ResidualCovered (a++b) := by
  intro h hp core sum hg key
  exact (List.mem_append.mp key).elim (x hp core sum hg) (y hp core sum hg)

theorem high_sound {keys : List Key} {txt : String}
    (pass : checkHigh keys txt = true) : ResidualCovered keys := by
  intro h hp core sum hg key
  have run : keys.foldlM (strictGroup txt.toUTF8) 0 = some txt.toUTF8.size := eq_of_beq pass
  obtain ⟨i,j,ok⟩ := visit run _ key
  obtain ⟨size,volume⟩ := ExactAlloc.decompose_stats h core sum
  have counts : h.count 3+h.count 4+h.count 5 ≤ h.length := by omega
  obtain ⟨a,b,branch⟩ := select ok counts
  have lowSum : 3*h.count 3+4*h.count 4+5*h.count 5+12 ≤ 6*h.length := by omega
  rw [strictFamily,ite_eq_left ⟨counts,lowSum⟩] at branch
  obtain ⟨d,perm,sorted⟩ := ExactAlloc.reorder (ExactAlloc.highs h)
  have bounds : ∀ x ∈ d, 6 ≤ x ∧ x ≤ h.length-1 := by
    intro x hx
    obtain ⟨mem,high⟩ := List.mem_filter.mp (perm.mem_iff.mp hx)
    have cap := graphic_degree_lt hg x mem
    exact ⟨of_decide_eq_true high,by omega⟩
  have dlen := perm.length_eq
  have dsum := perm.sum_nat
  obtain ⟨c,check⟩ := visitHigh_sound (h:=d) branch (by omega) (by omega)
    (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2) sorted
  simp only [List.reverse_nil,List.nil_append] at check
  have order : h.Perm (d ++ lowTail (h.count 3) (h.count 4) (h.count 5)) := by
    apply Multiset.coe_eq_coe.mp
    rw [ExactAlloc.decompose h core,← Multiset.coe_eq_coe.mpr perm]
    simp only [extrasD,lowTail,← Multiset.coe_add,Multiset.coe_replicate,
      Multiset.replicate_zero,add_zero]
    ac_rfl
  obtain ⟨t,cap,pl⟩ := accepted (ss:=[]) (by simp) check
  rw [← order.length_eq] at cap
  have target := (planaric_perm (order.append_right (List.replicate t 2))).mpr pl
  exact Nat.le_trans ((append_iff hp core sum hg t).mp target) cap




theorem low_sound {txt : String} (pass : checkLow seeds txt = true)
    {h : List ℕ} (hp : 8 ≤ h.length) (mx : h.length ≤ 15)
    (lo : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (exc : ∀ d : List ℕ, d.Perm h → exempt d = false) :
    T h ≤ (h.length-6)/2 := by
  have run : orders.foldlM (lowStep seeds txt.toUTF8) 0 = some txt.toUTF8.size :=
    eq_of_beq pass
  have idx : h.length ∈ orders := by
    exact List.mem_map.mpr ⟨h.length-8,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨i,j,ok⟩ := visit run _ idx
  obtain ⟨d,perm,ord⟩ := ExactAlloc.reorder h
  have dl := perm.length_eq
  have ds := perm.sum_nat
  have e : d ∈ enumerate h.length (6*h.length-12) (h.length-1) := by
    apply mem_enumerate.mpr
    refine ⟨dl,by omega,fun x hx => lo x (perm.mem_iff.mp hx),?_,ord⟩
    intro x hx
    have := graphic_degree_lt hg x (perm.mem_iff.mp hx)
    omega
  obtain ⟨code,check⟩ := visitLow_sound (h:=d) ok e (by simpa using exc d perm)
  simp only [List.reverse_nil,List.nil_append] at check
  obtain ⟨t,cost,pl⟩ := accepted seeds_ok check
  have target := (planaric_perm (perm.append_right (List.replicate t 2))).mp pl
  have upper := (append_iff hp lo sum hg t).mp target
  omega

end HalfBound.Strict
