import Mathlib.Data.Nat.Basic

/-!
The four-block allocation in the proof for σ ≤ 5.
This module checks the integer allocation, independently of the planar gadgets.
-/
namespace HalfBound.Strict

/-- A block of residual sum d containing o odd entries. Take b = 1
for a singleton and b = r for the possibly combined fourth block. -/
def NarrowBlock (r b d o : ℕ) : Prop :=
  d ≤ 2*r+b ∧ o ≤ b ∧ o ≤ d ∧ o%2 = d%2

/-- s single incidences and (d-s)/2 double incidences are admissible. -/
def NarrowSingles (r d o s : ℕ) : Prop :=
  max o (d-2*r) ≤ s ∧ s ≤ min d r ∧ s%2 = d%2

private theorem endpoints {r b d o : ℕ} (hb : b ≤ r)
    (h : NarrowBlock r b d o) :
    ∃ l u : ℕ, l ≤ b ∧ l ≤ u ∧ l%2 = d%2 ∧ u%2 = d%2 ∧
      (d ≤ 3*u ∨ (d+1 = 3*r ∧ d = 3*u+2)) ∧
      ∀ s : ℕ, l ≤ s → s ≤ u → s%2 = l%2 → NarrowSingles r d o s := by
  obtain ⟨hd, ho, hdo, hp⟩ := h
  let l := max o (d-2*r)
  have hl : l ≤ b ∧ l ≤ d ∧ l%2 = d%2 := by unfold l; omega
  let u := min d r - ((min d r - l)%2)
  have hu : l ≤ u ∧ u ≤ min d r ∧ u%2 = d%2 ∧ min d r ≤ u+1 := by
    unfold u
    omega
  refine ⟨l, u, hl.1, hu.1, hl.2.2, hu.2.2.1, ?_, ?_⟩
  · omega
  · intro s _ _ _
    unfold NarrowSingles
    exact ⟨by change l ≤ s; omega, by omega, by omega⟩

/-- Split a target between two parity intervals. -/
private theorem splitTarget {a A b B t : ℕ}
    (ha : a ≤ A) (hb : b ≤ B) (pa : a%2 = A%2) (pb : b%2 = B%2)
    (lo : a+b ≤ t) (hi : t ≤ A+B) (pt : t%2 = (a+b)%2) :
    ∃ i j : ℕ, i+j = t ∧ a ≤ i ∧ i ≤ A ∧ i%2 = a%2 ∧
      b ≤ j ∧ j ≤ B ∧ j%2 = b%2 := by
  refine ⟨min A (t-b), t - min A (t-b), ?_⟩
  omega

/-- All four upper endpoints together admit at least 2r single incidences.
Only a block of sum 3r-1 can lose anything by rounding, and three such
blocks would already exceed the total. -/
private theorem upperSum {r d₁ d₂ d₃ d₄ u₁ u₂ u₃ u₄ : ℕ}
    (hr : 2 ≤ r) (hd : d₁+d₂+d₃+d₄ = 6*r)
    (p₁ : u₁%2 = d₁%2) (p₂ : u₂%2 = d₂%2)
    (p₃ : u₃%2 = d₃%2) (p₄ : u₄%2 = d₄%2)
    (a : d₁ ≤ 3*u₁ ∨ (d₁+1 = 3*r ∧ d₁ = 3*u₁+2))
    (b : d₂ ≤ 3*u₂ ∨ (d₂+1 = 3*r ∧ d₂ = 3*u₂+2))
    (c : d₃ ≤ 3*u₃ ∨ (d₃+1 = 3*r ∧ d₃ = 3*u₃+2))
    (e : d₄ ≤ 3*u₄ ∨ (d₄+1 = 3*r ∧ d₄ = 3*u₄+2)) :
    2*r ≤ u₁+u₂+u₃+u₄ := by
  have : 6*r ≤ 3*(u₁+u₂+u₃+u₄)+4 := by omega
  omega

private theorem add_parity {a b c d : ℕ} (h : a%2 = b%2) (k : c%2 = d%2) :
    (a+c)%2 = (b+d)%2 := by omega

set_option maxHeartbeats 500000 in
/-- Existence of the four single-incidence counts in the narrow case.
Blocks 1–3 contain one vertex each. Block 4 may contain two. -/
theorem narrow_singles {r d₁ d₂ d₃ d₄ o₁ o₂ o₃ o₄ : ℕ}
    (hr : 2 ≤ r) (hd : d₁+d₂+d₃+d₄ = 6*r)
    (h₁ : NarrowBlock r 1 d₁ o₁) (h₂ : NarrowBlock r 1 d₂ o₂)
    (h₃ : NarrowBlock r 1 d₃ o₃)
    (h₄ : d₄ ≤ 3*r ∧ o₄ ≤ 2 ∧ o₄ ≤ d₄ ∧ o₄%2 = d₄%2) :
    ∃ s₁ s₂ s₃ s₄ : ℕ, s₁+s₂+s₃+s₄ = 2*r ∧
      NarrowSingles r d₁ o₁ s₁ ∧ NarrowSingles r d₂ o₂ s₂ ∧
      NarrowSingles r d₃ o₃ s₃ ∧ NarrowSingles r d₄ o₄ s₄ := by
  have h₄' : NarrowBlock r r d₄ o₄ := by unfold NarrowBlock; omega
  have one : 1 ≤ r := by omega
  obtain ⟨l₁,u₁,b₁,w₁,p₁,q₁,t₁,f₁⟩ := endpoints one h₁
  obtain ⟨l₂,u₂,b₂,w₂,p₂,q₂,t₂,f₂⟩ := endpoints one h₂
  obtain ⟨l₃,u₃,b₃,w₃,p₃,q₃,t₃,f₃⟩ := endpoints one h₃
  obtain ⟨l₄,u₄,b₄,w₄,p₄,q₄,t₄,f₄⟩ := endpoints (le_refl r) h₄'
  have hi := upperSum hr hd q₁ q₂ q₃ q₄ t₁ t₂ t₃ t₄
  clear t₁ t₂ t₃ t₄
  have lo : (l₁+l₂)+(l₃+l₄) ≤ 2*r := by omega
  have h₁₂ := add_parity (p₁.trans q₁.symm) (p₂.trans q₂.symm)
  have h₃₄ := add_parity (p₃.trans q₃.symm) (p₄.trans q₄.symm)
  obtain ⟨i,j,total,il,iu,ip,jl,ju,jp⟩ := splitTarget
    (A := u₁+u₂) (B := u₃+u₄) (Nat.add_le_add w₁ w₂) (Nat.add_le_add w₃ w₄) h₁₂ h₃₄
    lo (by omega) (by omega)
  obtain ⟨s₁,s₂,si,a,b,c,d,e,f⟩ :=
    splitTarget w₁ w₂ (p₁.trans q₁.symm) (p₂.trans q₂.symm) il iu ip
  obtain ⟨s₃,s₄,sj,g,h,k,m,n,p⟩ :=
    splitTarget w₃ w₄ (p₃.trans q₃.symm) (p₄.trans q₄.symm) jl ju jp
  exact ⟨s₁,s₂,s₃,s₄,by rw [Nat.add_assoc (s₁+s₂), si, sj, total],
    f₁ s₁ a b c,f₂ s₂ d e f,f₃ s₃ g h k,f₄ s₄ m n p⟩

#print axioms narrow_singles

end HalfBound.Strict
