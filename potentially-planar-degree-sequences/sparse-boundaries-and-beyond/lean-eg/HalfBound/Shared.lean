import BoundaryEG
namespace HalfBound

/-- Payment on an edge. `special` edges have no two-face strip. -/
structure Pay where
  four : ℕ
  pair : ℕ
  single : Bool
  cone : ℕ
  two : ℕ

def Pay.extra (q : Pay) (special : Bool) : ℕ :=
  if special = true ∧ q.four ≠ 0 then 1 else 0
def Pay.valid (q : Pay) : Prop := q.cone % 2 = 0
def Pay.units (q : Pay) (special : Bool) : ℕ :=
  q.four + q.extra special + 2*q.pair + q.single.toNat + q.cone + q.two
def Pay.threes (q : Pay) : ℕ := 2*(q.pair + q.single.toNat)
def Pay.fives (q : Pay) : ℕ := 12*q.cone
def Pay.twos (q : Pay) (special : Bool) : ℕ :=
  q.two + 2*q.extra special

inductive Spend : List (Bool × ℕ) → ℕ → ℕ → ℕ → ℕ → Prop
  | nil : Spend [] 0 0 0 0
  | cons {s : List (Bool × ℕ)} {a b c t : ℕ} (flag : Bool) (q : Pay)
      (ok : q.valid) (rest : Spend s a b c t) :
      Spend ((flag, q.units flag)::s) (q.threes+a) (q.four+b) (q.fives+c) (q.twos flag+t)

def units (s : List (Bool × ℕ)) := (s.map Prod.snd).sum
def extras (s : List (Bool × ℕ)) := s.countP Prod.fst

end HalfBound
