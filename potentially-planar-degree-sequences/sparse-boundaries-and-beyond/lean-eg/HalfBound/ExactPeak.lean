import HalfBound

/-! A bound on the number of high entries at the conjectured threshold.
The existing stability construction first gives many threes. This forces
a zero residual at the apex. Running the same spending algorithm on that
allocation gives a sharper estimate than dropping the count of highs. -/
namespace HalfBound
open SparseBoundary PlanarDegreeSequences

private theorem peak_even {s : Slots} {A B C T : ℕ} (sp : Spend s A B C T) :
    A%2=0 ∧ C%2=0 := by
  induction sp with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ ih => unfold Pay.threes Pay.fives; omega

theorem exact_many_three {h : List ℕ} (hp : 8 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (maxi : (h.length-4)/2 ≤ T h) : h.length - h.count 3 ≤ 105 := by
  have ht := minimum hp core sum hg
  have hc := cost_consequence hp (build hp core sum hg) ht
    (ht.2 _ (Budget.maximal_core_upper hg core hp sum))
  exact hc.2 0 (by omega)

/-- The residual term must vanish well before the large-order threshold. -/
theorem exact_no_residual {h : List ℕ} (sp : Split h) (hp : 223 ≤ h.length)
    (many : h.length - h.count 3 ≤ 105) {v D : ℕ} {r : List ℕ} {s : Slots}
    (ph : sp.high = (v+D)::r)
    (cap : D>0 → units s + D + r.length ≤ v + D + 3)
    (balance : 2*units s + D + 2*(if sp.high.length=1 then 3 else if sp.high.length=2 then 1 else 0)
      + 6*sp.high.length = sp.high.sum + 12) :
    D=0 := by
  have total := sp.sum
  have size := sp.len
  have bit := sp.bit
  have len := congrArg List.length ph
  rw [List.length_cons] at len
  have peak := (sp.bounds (v+D) (by simp [ph])).2
  by_cases pos : 0 < D
  · have bound := cap pos
    split_ifs at balance <;> omega
  · omega

/-- The short mode and odd mode both cost too little at this order.
In the regular mode b+z ≤ 2E+15, where 3E ≤ b+2 and E ≤ 8. -/
theorem exact_peak_strong {h : List ℕ} (hp : 223 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (maxi : (h.length-4)/2 ≤ T h) :
    h.length - h.count 3 - h.count 5 ≤ 31 ∧
    h.length - h.count 3 - h.count 4 - h.count 5 ≤ 16 := by
  have lo : 8 ≤ h.length := by omega
  have many := exact_many_three lo core sum hg maxi
  obtain ⟨sp⟩ := split_list lo core sum hg
  have sz := sp.len
  have size : 1 ≤ sp.high.length := by
    by_cases empty : sp.high = []
    · have total := sp.sum
      have bit := sp.bit
      simp only [empty,List.length_nil,List.sum_nil] at total
      omega
    exact List.length_pos_iff.mpr empty
  obtain ⟨v,D,r,s,ph,_,cap,_,len,ex,balance,_,deliver⟩ :=
    allocate sp.sorted (fun x hx => (sp.bounds x hx).1) sp.hs size
  have zero := exact_no_residual sp hp many ph cap balance
  subst D
  obtain ⟨A,B,C,t,spend,aa,bb,cc,cost⟩ :=
    spend_bounds s sp.a (h.count 4) sp.c sp.high.length len ex
  obtain ⟨Aeven,Ceven⟩ := peak_even spend
  have cert := deliver A B C t spend
  have plain : sp.high = v::r := by simpa using ph
  rw [← plain] at cert
  have done : MPlan ((sp.high : Multiset ℕ) + extrasD A B C t) :=
    ⟨_,Multiset.coe_toList _,cert.planar even_seed _ (Multiset.coe_toList _)⟩
  have final := assemble sp aa bb cc Aeven Ceven done
  have paid : T h ≤ t+4 := (minimum lo core sum hg).2 _ (by
    simpa [Budget.Feasible] using final)
  rcases cost with small|⟨E,N,R,rfl,ex8,eb,used,_,_,mode⟩
  · omega
  have total := sp.sum
  have save := sp.save
  have bit := sp.bit
  have al := sp.alen
  have cl := sp.clen
  have ha : h.count 3 ≤ A+1 := by
    by_cases pos : 0 < h.count 5
    · have := sp.prefer pos; omega
    · have := sp.even; omega
  have demand : 2*units s ≤ 3*h.count 3 + 2*h.count 4 + h.count 5 := by omega
  clear * - mode ha demand sz hp many maxi paid ex8 eb
  rcases mode with regular|odd
  · have main : h.count 4+sp.high.length ≤ 2*E+15 := by omega
    by_cases e : E=0 <;> omega
  · omega

theorem exact_peak {h : List ℕ} (hp : 318 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (maxi : (h.length-4)/2 ≤ T h) :
    h.length - h.count 3 - h.count 4 - h.count 5 ≤ 47 :=
  Nat.le_trans (exact_peak_strong (by omega) core sum hg maxi).2 (by decide)

end HalfBound

