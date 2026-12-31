import Mathlib.Data.Nat.Basic

/-!
Finite arithmetic reduction for the strict bound at orders at least 16.

A key is (N, x, b, y), in the order used in groups.txt.  Our three tests
use the net cost of the low components.  All arithmetic is on naturals:
a saving is added to the available budget, never subtracted from a fee.
This module proves coverage of the arithmetic parameters only.
-/

namespace HalfBound.Strict

set_option maxRecDepth 131072
set_option maxHeartbeats 0

abbrev Keys := List (ℕ × ℕ × ℕ × ℕ)

def edgeBound (N w d : ℕ) : ℕ :=
  if N ≤ 4 then N - (if d > 0 then 1 else 0)
  else if w = 0 then (if d = 0 then N+1 else N-1)
  else if d = 0 then 6 else 3

def apexOptions (d y : ℕ) : List (ℕ × ℕ) :=
  ((List.range (min d (y/6)+1)).map fun s => (6*s,2*(d-s))) ++
    (if 3 ≤ d then [(d-1,4)] else [])

/-- Place pairs of fours, place individual fours, or put all the fours
and as many pairs of fives as possible on the strips with cubic ends. -/
def rates (m V x w j t G : ℕ) : Bool :=
  let P := (V+1-m)/2
  let r := min (w/2) (V/2-x)
  let e := m-x
  let fee := if j%6=0 then 0 else 1
  let l := min j ((V+1-2*x-w-m)/2)
  decide (2*x ≤ V) &&
    ((decide (t+(V-x-min (x+r) P)+(if 2*r<w then 1 else 0)+
       (if x+r=0 then fee else 0) ≤ G+j/6) ||
     decide (x ≤ P ∧ t+max (2*e) (max (V+e-2*x-w) (m-1))+
       fee+(if V<w+2*x+m then 1 else 0) ≤ G+j/6)) ||
     decide (0<x ∧ m≤x ∧ 2*x+w+m ≤ V+1 ∧
       t+(V-2*x-w-l)+(if (j-l)%6=0 then 0 else 1) ≤ G+(j-l)/6))

def attempt (m u x w y G : ℕ) (ft : ℕ × ℕ) : Bool :=
  let f := ft.1
  let t := ft.2
  decide (f ≤ y) &&
  ((List.range (min 2 ((y-f)/5)+1)).any fun q =>
    let V := u-4*q
    decide (4*q ≤ u ∧ (q = 0 ∨ 3*m < V+4)) &&
    rates m V x w (y-f-5*q) t G)

/-- N, x, w, y, d describe a residual state. The total number b of
fours affects only the budget, which is B(p)-1. -/
def test (N x w y d b : ℕ) : Bool :=
  let u := 3*x+w+y-d-(if N = 2 then 1 else 0)
  (apexOptions d y).any (attempt (edgeBound N w d) u x w y ((N+2*x+b+2*y-6)/2))

def lower (N x w y : ℕ) : ℕ :=
  max w (max (16-(N+2*x+2*y)) (6-(N+2*y)))

def upper (N x w y : ℕ) : ℕ :=
  if N ≤ 4 then w else 69-N-2*x-2*y

/-- Success for the first admissible b proves the row by monotonicity.
Otherwise check each b individually. -/
def row (ks : Keys) (N x w y d : ℕ) : Bool :=
  let a := lower N x w y
  let z := upper N x w y
  decide (z < a ∨ 3*x+w+y < d+(if N = 2 then 1 else 0)) ||
  test N x w y d a ||
  (List.range (z+1-a)).all fun i =>
    let b := a+i
    test N x w y d b || ks.contains (N,x,b,y)

def scan (ks : Keys) : Bool :=
  (List.range 68).all fun n =>
    let N := n+2
    (List.range ((69-N)/2+1)).all fun y =>
      (List.range ((69-N-2*y)/2+1)).all fun x =>
        decide (N = 2 ∧ y+1 < x) ||
        (List.range (y+(if N = 2 then 1 else 0)-x+1)).all fun d =>
          (List.range (69-N-2*x-2*y+1)).all fun w => row ks N x w y d

end HalfBound.Strict
