import Direct

/-!
# Small orders and uniform witnesses without enumeration

At orders six and seven, adding respectively zero and one two
puts the list on the upper sparse boundary. The obstructions there
are exactly the maximizers, because one more two always suffices.
-/
namespace HalfBound.Strict
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Spectrum
open PlanarDegreeSequences.Extremal
set_option maxHeartbeats 800000

def allBound (p : ℕ) : ℕ := if p=7 then 2 else (p-4)/2

private theorem core_positive {h : List ℕ} (hp : 4 ≤ h.length)
    (lo : ∀ x ∈ h, 3 ≤ x) : ∃ x ∈ h, 0 < x := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (show 0 < h.length by omega)
  exact ⟨x,hx,by have := lo x hx; omega⟩

private theorem small_feasible {h : List ℕ} (hp : 4 ≤ h.length) (mx : h.length ≤ 7)
    (lo : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    Budget.Feasible h 0 (allBound h.length) := by
  let t := allBound h.length
  let d := List.replicate t 2 ++ h
  have l : d.length = t+h.length := by simp [d]
  have s : d.sum = 2*t+h.sum := by simp [d,Nat.mul_comm]
  have deg (x) (hx : x ∈ d) : 2 ≤ x := by
    rcases List.mem_append.mp hx with hx|hx
    · exact (List.eq_of_mem_replicate hx).ge
    · exact le_trans (by decide) (lo x hx)
  have one : d.count 1=0 := List.count_eq_zero.mpr fun hx => by have := deg 1 hx; omega
  have gra : Graphic d := Budget.graphic_add_twos hg (core_positive hp lo) t
  have non : d ≠ [] := List.length_pos_iff.mp (by omega)
  have volume : d.sum+2+2*d.count 1 ≤ 4*d.length := by
    unfold t allBound at l s; split_ifs at l s <;> omega
  simp only [Budget.Feasible,List.replicate_zero,List.append_nil]
  apply (first_boundary d non (fun x hx => le_trans (by decide) (deg x hx)) gra volume).mpr
  intro exc
  have six : d.length = 6 := exc.length_eq
  unfold t allBound at l; split_ifs at l <;> omega

/-- At four and five the cap and the sum leave a single degree list. -/
private theorem only_small {h : List ℕ} (hp : 4 ≤ h.length) (mx : h.length ≤ 5)
    (lo : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    h.Perm (symmetric h.length) := by
  obtain ⟨s,perm,sort⟩ := ExactAlloc.reorder h
  have size := perm.length_eq
  have bounds (i) (hi : i ∈ s) : 3 ≤ i ∧ i < h.length :=
    ⟨lo i (perm.mem_iff.mp hi), graphic_degree_lt hg i (perm.mem_iff.mp hi)⟩
  rw [←perm.sum_nat] at sum
  apply perm.symm.trans
  match s with
  | [a,b,c,d] =>
    simp only [List.length_cons,List.length_nil] at size
    simp [List.mem_cons] at bounds
    have eq : a=3 ∧ b=3 ∧ c=3 ∧ d=3 := by omega
    rw [←size,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]
    exact List.Perm.refl _
  | [a,b,c,d,e] =>
    simp only [List.length_cons,List.length_nil] at size
    simp [List.mem_cons] at bounds
    simp [List.pairwise_cons] at sort
    simp only [List.sum_cons,List.sum_nil] at sum
    have eq : a=4 ∧ b=4 ∧ c=4 ∧ d=3 ∧ e=3 := by omega
    rw [←size,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2]
    exact List.Perm.refl _
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_::_ =>
    simp only [List.length_cons,List.length_nil] at size; omega

/-- Identify the obstructions after adding p-6 twos. -/
private theorem small_obstruction {h : List ℕ} (hp : 6 ≤ h.length) (mx : h.length ≤ 7)
    (lo : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    ¬ Budget.Feasible h 0 (h.length-6) ↔
    h.Perm (symmetric h.length) ∨ (h.length=6 ∧ h.Perm [5,4,4,4,4,3]) := by
  let t := h.length-6
  let d := List.replicate t 2 ++ h
  have len : d.length = t+h.length := by simp [d]
  have vol : d.sum + 2*0 = 4*d.length := by simp [d,t]; omega
  have non : d ≠ [] := List.length_pos_iff.mp (by omega)
  have gra : Graphic d := Budget.graphic_add_twos hg (core_positive (by omega) lo) t
  have tag {s : List ℕ} (e : h.Perm s) : d.Perm (profile s t 0) := by
    simp only [profile,List.replicate_zero,List.append_nil]
    exact List.perm_append_comm.trans (e.append_right _)
  simp only [Budget.Feasible,List.replicate_zero,List.append_nil]
  constructor
  · intro bad
    obtain ⟨s,perm,sort⟩ := ExactAlloc.reorder h
    have low : ∀ x ∈ s, 3 ≤ x := fun x hx => lo x (perm.mem_iff.mp hx)
    have ban := (second_boundary d s t 0 non ⟨sort,low⟩ (tag perm.symm) gra vol).mp bad
    have size := perm.length_eq
    have cap (i) (hi : i ∈ s) : i < h.length :=
      graphic_degree_lt hg i (perm.mem_iff.mp hi)
    have mass := perm.sum_nat
    have length : (profile s t 0).length = h.length+(h.length-6) := by
      simp [profile,t,size]
    rcases ban with five|⟨a,b,c,_,eq⟩|eq|eq|eq|eq|eq|eq
    · omega
    · subst s
      have hi := cap a (by simp)
      have hj := cap b (by simp)
      have hk := cap c (by simp)
      simp only [List.length_cons,List.length_nil] at size
      simp only [List.sum_cons,List.sum_nil] at mass
      left
      apply perm.symm.trans
      rw [show h.length=6 by omega,show a=5 by omega,show b=5 by omega,show c=5 by omega]
      exact List.Perm.refl _
    · rw [eq] at length
      simp at length
      have six : h.length=6 := by omega
      right
      refine ⟨six,perm.symm.trans ?_⟩
      simp [profile,t,six] at eq
      exact eq ▸ List.Perm.refl _
    · rw [eq] at length; simp at length; omega
    · rw [eq] at length; simp at length; omega
    · have two : s.count 2=0 := List.count_eq_zero.mpr fun hx => by have := low 2 hx; omega
      have count := congrArg (List.count 2) eq
      simp [profile,t,two] at count
      omega
    · rw [eq] at length; simp at length; omega
    · rw [eq] at length
      simp at length
      have seven : h.length=7 := by omega
      left
      apply perm.symm.trans
      rw [seven]
      have es : s ++ [2] = [6,6,6,3,3,3,3] ++ [2] := by
        simpa [profile,t,seven] using eq
      rw [List.append_cancel_right es]
      exact List.Perm.refl _
  · rintro (e|⟨six,e⟩)
    · apply upper_obstructions_nonplanar (tag e) vol
      rcases show h.length=6 ∨ h.length=7 by omega with six|seven
      · unfold t; rw [six]
        exact .inr (.inl ⟨5,5,5,by decide,rfl⟩)
      · unfold t; rw [seven]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
    · apply upper_obstructions_nonplanar (tag e) vol
      unfold t; rw [six]
      exact .inr (.inr (.inl rfl))

/-- This form of the small-order result uses only the two sparse
boundary theorems, so it has no computational dependency on order eight. -/
theorem small_orders {h : List ℕ} (hp : 4 ≤ h.length) (mx : h.length ≤ 7)
    (lo : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    Budget.IsMinimum h 0 (T h) ∧ T h ≤ allBound h.length ∧
    (T h = allBound h.length ↔
      h.Perm (symmetric h.length) ∨ (h.length=6 ∧ h.Perm [5,4,4,4,4,3])) := by
  have avail := small_feasible hp mx lo sum hg
  obtain ⟨m,mi⟩ := Budget.exists_minimum (h:=h) (ℓ:=0) ⟨_,avail⟩
  have up := mi.2 _ avail
  rw [T_of_minimum mi]
  refine ⟨mi,up,?_⟩
  by_cases short : h.length ≤ 5
  · have zero : allBound h.length = 0 := by unfold allBound; split <;> omega
    exact ⟨fun _ => .inl (only_small hp short lo sum hg),fun _ => by omega⟩
  rw [←small_obstruction (by omega) mx lo sum hg,
      Budget.minimum_iff (core_positive hp lo) mi]
  unfold allBound at up ⊢
  split_ifs at up ⊢ <;> omega

/-- The admissibility and equality statement for the three-pole list at
every order, including its exceptional cost two at order seven. -/
theorem symmetric_minimum_all {p : ℕ} (hp : 4 ≤ p) :
    (symmetric p).length=p ∧ (∀ x ∈ symmetric p, 3 ≤ x) ∧
    (symmetric p).sum+12=6*p ∧ Graphic (symmetric p) ∧
    Budget.IsMinimum (symmetric p) 0 (allBound p) := by
  have len : (symmetric p).length=p := by simp [symmetric]; omega
  have lo : ∀ x ∈ symmetric p, 3 ≤ x := by
    intro x hx
    simp only [symmetric,List.mem_cons,List.mem_replicate] at hx
    omega
  have sum : (symmetric p).sum+12=6*p := by simp [symmetric]; omega
  have g : Graphic (symmetric p) := by
    simpa only [symmetric,show p-3+2=p-1 by omega] using symmetric_graphic (p-3)
  refine ⟨len,lo,sum,g,?_⟩
  by_cases large : 8 ≤ p
  · simpa only [allBound,ite_eq_right (show p ≠ 7 by omega)] using (symmetric_minimum p large).2
  obtain ⟨mi,_,cases⟩ := small_orders (by omega) (by omega) lo (by omega) g
  have eq := cases.mpr (.inl (by rw [len]))
  rw [len] at eq
  rwa [←eq]

theorem minimum_all {h : List ℕ} (hp : 4 ≤ h.length)
    (lo : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    Budget.IsMinimum h 0 (T h) := by
  by_cases large : 8 ≤ h.length
  · exact minimum large lo sum hg
  · exact (small_orders hp (by omega) lo sum hg).1

theorem greatest_of_upper {p : ℕ} (hp : 4 ≤ p)
    (upper : ∀ h : List ℕ, h.length=p → (∀ x ∈ h, 3 ≤ x) →
      h.sum+12=6*p → Graphic h → T h ≤ allBound p) :
    IsGreatest (budgets p) (allBound p) ∧ M p = allBound p ∧ T (symmetric p) = M p := by
  obtain ⟨len,lo,sum,gr,mi⟩ := symmetric_minimum_all hp
  have attained : IsGreatest (budgets p) (allBound p) := by
    refine ⟨⟨symmetric p,len,lo,sum,gr,mi⟩,?_⟩
    rintro m ⟨h,rfl,low,vol,hg,hm⟩
    rw [←T_of_minimum hm]
    exact upper h rfl low vol hg
  have eq : M p = allBound p := attained.csSup_eq
  exact ⟨attained,eq,(T_of_minimum mi).trans eq.symm⟩

/-- The small-order maximum does not depend on the finite checks. -/
theorem small_maximum {p : ℕ} (hp : 4 ≤ p) (mx : p ≤ 7) :
    IsGreatest (budgets p) (allBound p) ∧ M p = allBound p ∧ T (symmetric p) = M p := by
  apply greatest_of_upper hp
  rintro h rfl lo sum hg
  exact (small_orders hp mx lo sum hg).2.1

/-- The extra list of order six is admissible, distinct from the
symmetric list, and has minimum budget one. -/
theorem six_tie :
    let h : List ℕ := [5,4,4,4,4,3]
    Graphic h ∧ ¬ h.Perm (symmetric 6) ∧ T h = 1 := by
  let h : List ℕ := [5,4,4,4,4,3]
  have lo : ∀ x ∈ h, 3 ≤ x := by decide
  have sum : h.sum+12=6*h.length := by decide
  have g : Graphic h := (graphic_iff_cap lo sum).mpr (by decide)
  have eq := (small_orders (by decide) (by decide) lo sum g).2.2.mpr
    (.inr ⟨rfl,List.Perm.refl _⟩)
  exact ⟨g,by decide,eq.trans (by decide)⟩

#print axioms small_orders
#print axioms small_maximum
#print axioms symmetric_minimum_all
#print axioms six_tie
end HalfBound.Strict
