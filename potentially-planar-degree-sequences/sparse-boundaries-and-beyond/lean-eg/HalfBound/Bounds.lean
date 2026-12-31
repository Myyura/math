import BudgetLower
import HalfBound.Spend
/-! Translate the construction estimates to the extrema of minimum budgets.
The set of admissible budgets is bounded and the maximum is attained. -/
namespace HalfBound
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Extremal

/-- The two estimates use a single drawing. The variable d may be
any upper bound for the distance below the witness (p-5)/2. -/
def GoodCost (a p T : ℕ) : Prop :=
  (T ≤ 36 ∨ 2*T ≤ p+27) ∧
  ∀ d : ℕ, p ≤ 2*T+5+2*d → p-a ≤ 105+12*d

def Estimates (h : List ℕ) : Prop :=
  ∃ t, Planaric (List.replicate t 2 ++ h) ∧ GoodCost (h.count 3) h.length t

def Builder : Prop := ∀ {h : List ℕ}, 8 ≤ h.length → (∀ x ∈ h, 3 ≤ x) →
  h.sum + 12 = 6*h.length → Graphic h → Estimates h

theorem low_cost {a p t : ℕ} (small : t ≤ 36) : GoodCost a p t :=
  ⟨Or.inl small,by intro d hd; omega⟩

/-- Keep the strip count and the cost of the apex until the end.
In the efficient case, the factor six pays for twelve fives per
unit. In the other case, adding the two bounds eliminates a. -/
theorem cost_of_spend {p a b c z η ε E R N D t f : ℕ}
    (size : p = a+b+c+z) (tiny : 3 ≤ z+2*η)
    (eb : 3*E ≤ b+2) (ex : E ≤ 8) (t8 : t ≤ 8) (td : 2*t ≤ D+8)
    (ap : f+12*t ≤ 6*D ∨ c ≤ D+41)
    (buy : c ≤ 12*N+23+f+ε ∨ R ≤ z+4)
    (cap : 2*(N+R)+2*E+D ≤ 2*a+c+1)
    (mode : 2*(N+R)+2*E+D+2*η+ε ≤ a+c+2 ∨
      4*(N+R)+2*E+D ≤ a+c+2*z+10) :
    GoodCost a p (2*E+R+t+4) := by
  have strip : 12*E ≤ 5*b+7 := by
    by_cases h : E=0 <;> omega
  have modest : 8*E ≤ 2*b+20 := by omega
  have apex : 6*t ≤ 2*D+32 := by omega
  constructor
  · right
    clear buy ap cap
    have : 4*t ≤ D+24 := by omega
    rcases mode with regular|odd <;> omega
  intro d near
  rcases mode with regular|odd
  · have main : b+z+2*N+D+2*η+ε ≤ 2*E+2*t+15+2*d := by omega
    rcases buy with spent|short
    · rcases ap with rich|poor
      · have six := Nat.mul_le_mul_left 6 main
        clear * - six spent rich strip tiny size
        omega
      · clear * - size poor main t8 ex
        omega
    · clear * - short near apex main modest
      omega
  · clear buy ap
    have first : 2*b+a+c+D+4*N ≤ 6*E+4*t+36+4*d := by omega
    have second : b+z+D+2*N ≤ a+2*E+2*t+14+2*d := by omega
    clear * - first second modest size apex
    omega

theorem cost_consequence {h : List ℕ} {t : ℕ} (hp : 8 ≤ h.length)
    (est : Estimates h) (minimum : Budget.IsMinimum h 0 t)
    (old : t ≤ h.length-6) :
    2*t ≤ h.length + 30 ∧
    ∀ d : ℕ, h.length ≤ 2*t+5+2*d → h.length-h.count 3 ≤ 105+12*d := by
  obtain ⟨T,pl,h1,h2⟩ := est
  have mt := minimum.2 T (by simpa [Budget.Feasible] using pl)
  exact ⟨by omega,fun d hd => h2 d (by omega)⟩


/-- The finite inequalities of Theorem 1.4, with attainment. -/
theorem maximum_bounds (build : Builder) {p : ℕ} (hp : 8 ≤ p) :
    IsGreatest (budgets p) (M p) ∧ (p-4)/2 ≤ M p ∧ M p ≤ min (p-6) (p/2+15) := by
  obtain ⟨greatest,low,old⟩ := maximum_and_bounds hp
  refine ⟨greatest,low,le_min old ?_⟩
  obtain ⟨h,rfl,core,sum,hg,minimum⟩ := greatest.1
  have := (cost_consequence hp (build hp core sum hg) minimum (minimum.2 _ (Budget.maximal_core_upper hg core hp sum))).1
  omega

/-- Equivalently, the deviation from one half is uniformly bounded. -/
theorem leading_term (build : Builder) {p : ℕ} (hp : 8 ≤ p) :
    p ≤ 2*M p+5 ∧ 2*M p ≤ p+30 := by
  obtain ⟨_,lb,ub⟩ := maximum_bounds build hp
  omega

/-- Theorem 5.1 with an explicit absolute constant. The minimum
hypothesis includes realizability and optimality. -/
theorem stability (build : Builder) {h : List ℕ} {t : ℕ} (hp : 8 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum + 12 = 6*h.length) (hg : Graphic h)
    (minimum : Budget.IsMinimum h 0 t) :
    h.length - h.count 3 ≤ 105 + 12*(M h.length - t) := by
  have lo := (leading_term build hp).1
  exact (cost_consequence hp (build hp core sum hg) minimum
    (minimum.2 _ (Budget.maximal_core_upper hg core hp sum))).2 _ (by omega)

/-- Sublinear deficit also implies a sublinear number of noncubic
entries. The quantifier over integers k is the epsilon test with 1/k.
The family is indexed by the order and need not attain the maximum. -/
theorem sublinear (build : Builder) (h : ℕ → List ℕ) (t : ℕ → ℕ)
    (ok : ∀ p, 8 ≤ p → (h p).length = p ∧ (∀ x ∈ h p, 3 ≤ x) ∧
      (h p).sum + 12 = 6*p ∧ Graphic (h p) ∧ Budget.IsMinimum (h p) 0 (t p))
    (near : ∀ k : ℕ, ∃ N, ∀ p, N ≤ p → k * (p - 2*t p) ≤ p) :
    ∀ k : ℕ, ∃ N, ∀ p, N ≤ p → k * (p - (h p).count 3) ≤ p := by
  intro k
  obtain ⟨N,hN⟩ := near (24*k)
  refine ⟨N+8+210*k,?_⟩
  intro p hp
  obtain ⟨len,core,sum,hg,minimum⟩ := ok p (by omega)
  have d := (cost_consequence (h := h p) (by omega)
    (build (by omega) core (by omega) hg) minimum
    (minimum.2 _ (Budget.maximal_core_upper hg core (by omega) (by omega)))).2
  rw [len] at d
  have big := Nat.mul_le_mul_left k (d (p-2*t p) (by omega))
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm k 12, Nat.mul_assoc,
      Nat.mul_comm k 105] at big
  have small := hN p (by omega)
  rw [Nat.mul_assoc] at small
  omega

end HalfBound
