import HalfBound.Assembly
import HalfBound.BetterCone
import HalfBound.Realize
import HalfBound.Core
import HalfBound.Bounds

/-! Assemble the construction and its two estimates. The adjusted
high list is the only part passed to the ordered allocation algorithm.
All steps after that allocation, including its realization as a graph,
are proved here or in the imported gadget lemmas. -/
namespace HalfBound
open SparseBoundary

private theorem pairs_even {s : Slots} {A B C T : ℕ} (sp : Spend s A B C T) :
    A%2=0 ∧ C%2=0 := by
  induction sp with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ ih => unfold Pay.threes Pay.fives; omega

private theorem realize_payments {m : Multiset ℕ} (cert : Delivers m) : MPlan m :=
  ⟨m.toList,Multiset.coe_toList m,cert.planar even_seed _ (Multiset.coe_toList m)⟩

private theorem high_empty {h : List ℕ} (sp : Split h) (empty : sp.high = []) :
    Estimates h := by
  have hp : Planaric [] :=
    planaric_of_small_core ⟨⟨0⟩,fun i => Fin.elim0 i⟩ (by decide) (by decide)
  have done : MPlan ((sp.high : Multiset ℕ) + extrasD 0 0 0 0) :=
    ⟨[],by simp [empty,extrasD],hp⟩
  exact ⟨_,assemble sp (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl rfl done,
    low_cost (by decide)⟩

/-- The excess at the apex can be paid using the available fives.
When there are at most three high entries, the better estimate for a
complete graph compensates for its nontriangular edge count. -/
private theorem apex_bound {h : List ℕ} (sp : Split h) {v D : ℕ} {r : List ℕ} {s : Slots}
    (ph : sp.high.Perm ((v+D)::r))
    (cap : D>0 → units s + D + r.length ≤ v + D + 3)
    (tight : D>0 → sp.high.length ≤ 3 → units s + D + r.length = v + D)
    (balance : 2*units s + D + 2*(if sp.high.length=1 then 3 else if sp.high.length=2 then 1 else 0)
      + 6*sp.high.length = sp.high.sum + 12) :
    2*units s + D ≤ 3*h.count 3 + 2*h.count 4 + h.count 5 ∧ D ≤ sp.c+8 := by
  have total := sp.sum
  have len := sp.len
  have size := ph.length_eq
  rw [List.length_cons] at size
  have peak := (sp.bounds (v+D) (ph.mem_iff.mpr (by simp))).2
  have bit := sp.bit
  have alen := sp.alen
  have save := sp.save
  constructor
  · omega
  by_cases pos : D>0
  · by_cases small : sp.high.length ≤ 3
    · have full := tight pos small
      split_ifs at balance <;> omega
    · have cone_limit := cap pos
      split_ifs at balance <;> omega
  · omega

/-- With an allocation on the high vertices, the construction gives
a single simple planar realization satisfying the simultaneous bounds. -/
theorem combine (allocate : ∀ {h : List ℕ}, h.Pairwise (· ≥ ·) →
    (∀ x ∈ h, 6 ≤ x) → h.sum%2=0 → 1 ≤ h.length → Alloc h) : Builder := by
  intro h hp core sum graphic
  obtain ⟨sp⟩ := split_list hp core sum graphic
  by_cases empty : sp.high = []
  · exact high_empty sp empty
  have size : 1 ≤ sp.high.length := List.length_pos_iff.mpr empty
  obtain ⟨v,D,r,s,ph,even,cap,tight,len,ex,balance,_,deliver⟩ :=
    allocate sp.sorted (fun x hx => (sp.bounds x hx).1) sp.hs size
  have pm : sp.high.Perm ((v+D)::r) := ph ▸ List.Perm.refl _
  have limit := (apex_bound sp pm cap tight balance).2
  obtain ⟨f,t,avail,_,_,ef,t8,td,_,_,rich,at_v⟩ := better_apex even limit
  obtain ⟨A,B,C,T,spend,aa,bb,cc,cost⟩ :=
    spend_bounds s sp.a (h.count 4) (sp.c-f) sp.high.length len ex
  obtain ⟨Aeven,Ceven⟩ := pairs_even spend
  have raised := raise_apex (realize_payments (deliver A B C T spend)) at_v
  rw [← Multiset.coe_eq_coe.mpr pm] at raised
  have final := assemble sp aa bb (by omega : C+f ≤ sp.c) Aeven (by omega) raised
  refine ⟨_,final,?_⟩
  rcases cost with small|⟨E,N,R,rfl,ex8,eb,used,buy,cap',mode⟩
  · exact low_cost (by omega)
  let η := if sp.high.length=1 then 3 else if sp.high.length=2 then 1 else 0
  have tiny : 3 ≤ sp.high.length+2*η := by unfold η; split_ifs <;> omega
  have hu : 2*units s + D + 2*η + sp.par =
      3*h.count 3 + 2*h.count 4 + h.count 5 := by
    have hsum := sp.sum
    unfold η
    omega
  have save := sp.save
  have bit := sp.bit
  have al := sp.alen
  have cl := sp.clen
  have ha : h.count 3 ≤ A+1 := by
    by_cases pos : 0 < h.count 5
    · have := sp.prefer pos; omega
    · have := sp.even; omega
  have sz := sp.len
  apply cost_of_spend (z:=sp.high.length) (b:=h.count 4) (c:=h.count 5)
    (N:=N) (ε:=sp.par) (f:=f) (by omega) tiny eb ex8 t8 td
  · rcases rich with good|poor
    · exact Or.inl good.2
    · exact Or.inr (by omega)
  · omega
  · omega
  · rcases mode with h1|h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end HalfBound
