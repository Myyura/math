import HalfBound.Core
namespace HalfBound
/-- A rolling trace with a free cyclic choice of the next retiring vertex. -/
inductive FlexTrace : ℕ → ℕ → ℕ → Bool → Bool → Bool → Multiset ℕ → Slots → Prop
  | start : FlexTrace 2 2 2 true true true 0 []
  | swap {a b c i j k t s} : FlexTrace a b c i j k t s → FlexTrace b a c i k j t s
  | rotate {a b c i j k t s} : FlexTrace a b c i j k t s → FlexTrace c a b j k i t s
  | ab {a b c j k t s} (w : ℕ) : FlexTrace a b c true j k t s →
      FlexTrace (a+w) (b+w) c false j k t ((true,w)::s)
  | ac {a b c i k t s} (w : ℕ) : FlexTrace a b c i true k t s →
      FlexTrace (a+w) b (c+w) i false k t ((true,w)::s)
  | bc {a b c i j t s} (w : ℕ) : FlexTrace a b c i j true t s →
      FlexTrace a (b+w) (c+w) i j false t ((true,w)::s)
  | grow {a b c i j k t s} : FlexTrace a b c i j k t s →
      FlexTrace (b+1) (c+1) 3 k true true ((a+1)::ₘt) s
  | cross {a b c i j k t s} (w : ℕ) : FlexTrace a b c i j k t s →
      FlexTrace (b+1) (c+1) (3+w) k true true ((a+1+w)::ₘt) ((true,w)::s)
  | strip {a b c i j t s} (w : ℕ) : FlexTrace a b c i j true t s →
      FlexTrace (b+1+w) (c+1+w) 3 false true true ((a+1)::ₘt) ((false,w)::s)


def FlexPack (t : Multiset ℕ) (s : Slots) : Prop :=
  ∃ a b c i j k r, FlexTrace a b c i j k r s ∧ t = a::ₘb::ₘc::ₘr

theorem Pack.flex {t s} (h : Pack t s) : FlexPack t s := by
  obtain ⟨a,b,c,i,j,k,r,tr,rfl⟩ := h
  refine ⟨a,b,c,i,j,k,r,?_,rfl⟩
  induction tr with
  | start => exact .start
  | swap _ ih => exact .swap ih
  | ab w _ ih => exact .ab w ih
  | ac w _ ih => exact .ac w ih
  | bc w _ ih => exact .bc w ih
  | grow _ ih => exact .grow ih
  | cross w _ ih => exact .cross w ih
  | strip w _ ih => exact .strip w ih

end HalfBound
