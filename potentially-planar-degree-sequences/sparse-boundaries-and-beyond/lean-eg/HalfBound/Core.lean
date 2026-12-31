import HalfBound.Delay

namespace HalfBound

def Pack (t : Multiset ℕ) (s : Slots) : Prop :=
  ∃ a b c i j k r, Trace a b c i j k r s ∧ t = a::ₘb::ₘc::ₘr

/-- A single isolated vertex, a weighted edge, or the actual stack
and its final degree profile. A certificate is retained even before
any of the low vertices are supplied. -/
def Layout (u : Multiset ℕ) (s : Slots) : Prop :=
  (u = 0::ₘ0 ∧ s = []) ∨
  (∃ w : ℕ, u = (1+w)::ₘ(1+w)::ₘ0 ∧ s = [(true,w)]) ∨
  Pack u s

/-- A payment plan for the high vertices before distributing the low
degrees. The input order is preserved. Only its first vertex may still have
an even demand D after all payments. -/
def Alloc (h : List ℕ) : Prop :=
  ∃ (v D : ℕ) (r : List ℕ) (s : Slots), h = (v+D)::r ∧ D%2=0 ∧
    (D>0 → units s + D + r.length ≤ v + D + 3) ∧
    (D>0 → h.length ≤ 3 → units s + D + r.length = v + D) ∧
    s.length ≤ h.length+4 ∧ extras s ≤ 8 ∧
    2*units s + D + 2*(if h.length=1 then 3 else if h.length=2 then 1 else 0)
      + 6*h.length = h.sum + 12 ∧
    Layout (↑(v::r) : Multiset ℕ) s ∧
    ∀ A B C T, Spend s A B C T → Delivers (((v::r : List ℕ) : Multiset ℕ) + extrasD A B C T)

end HalfBound
