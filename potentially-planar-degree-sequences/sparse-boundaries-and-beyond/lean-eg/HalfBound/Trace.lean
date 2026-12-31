import HalfBound.Shared
namespace HalfBound
abbrev Slots := List (Bool × ℕ)
/-- A triangle at the growing end of a stack. The three flags indicate
which edges AB, AC, BC can still be used for a payment. The youngest
corner is C. The multiset records degrees of retired vertices. -/
inductive Trace : ℕ → ℕ → ℕ → Bool → Bool → Bool → Multiset ℕ → Slots → Prop
  | start : Trace 2 2 2 true true true 0 []
  | swap {a b c i j k t s} : Trace a b c i j k t s → Trace b a c i k j t s
  | ab {a b c j k t s} (w : ℕ) : Trace a b c true j k t s →
      Trace (a+w) (b+w) c false j k t ((true,w)::s)
  | ac {a b c i k t s} (w : ℕ) : Trace a b c i true k t s →
      Trace (a+w) b (c+w) i false k t ((true,w)::s)
  | bc {a b c i j t s} (w : ℕ) : Trace a b c i j true t s →
      Trace a (b+w) (c+w) i j false t ((true,w)::s)
  | grow {a b c i j k t s} : Trace a b c i j k t s →
      Trace (b+1) (c+1) 3 k true true ((a+1)::ₘt) s
  | cross {a b c i j k t s} (w : ℕ) : Trace a b c i j k t s →
      Trace (b+1) (c+1) (3+w) k true true ((a+1+w)::ₘt) ((true,w)::s)
  | strip {a b c i j t s} (w : ℕ) : Trace a b c i j true t s →
      Trace (b+1+w) (c+1+w) 3 false true true ((a+1)::ₘt) ((false,w)::s)
end HalfBound
