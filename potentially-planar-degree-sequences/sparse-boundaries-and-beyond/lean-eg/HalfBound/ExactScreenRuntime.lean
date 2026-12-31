import HalfBound.ExactPay

/-! Computable predicates used in the finite reduction. Each successful
branch describes a particular sufficient payment, never a lower bound. -/
namespace HalfBound

def payLimit (N w d : Nat) : Nat :=
  if N ≤ 4 then N-(if d>0 then 1 else 0)
  else if w=0 then (if d=0 then N+1 else N-1)
  else if d=0 then 6 else 3

def lowFee (l j : Nat) : Nat :=
  if (l=0 ∧ j%6=0) ∨ (l=2 ∧ (j=1 ∨ j=2)) then 0
  else if l=0 ∧ 6≤j then 2
  else if l=0 ∧ 3≤j then 3
  else 4

def fourFee (s : Nat) := if s=0 then 0 else 1

def ApexPay (d f t : Nat) : Prop :=
  (f=0 ∧ t=2*d) ∨ (3≤d ∧ f=d-1 ∧ t=4) ∨ (1≤d ∧ f=6 ∧ t=2*d-2)


namespace Tests

def reserve (m V x w j t G l : Nat) : Bool :=
  let H := x-l
  let e := m-H
  let P := payPairs V m
  decide (l≤x ∧ 2*H≤V) &&
  (decide (t+(V-H-min H P)+lowFee l j+fourFee w ≤ G) ||
   (decide (H≤P) &&
    (decide (t+max (2*e) (max (V+e-2*H-w) (m-1))+lowFee l j+fourFee (w+2*H+m-V) ≤ G) ||
     (decide (0<H ∧ m<V) && (List.range (min (min j (P-H)) 8 + 1)).any fun r =>
       let S := payRoom V m H
       let L := min m H
       decide (2*(H+r)+w ≤ S ∧ (L=m ∨ H+r ≤ payPairs S L) ∧
         t+(V-2*H-w-r)+lowFee l (j-r) ≤ G)))))

def test (m V x w j t G : Nat) : Bool :=
  decide (t+V+lowFee x j+fourFee w ≤ G) ||
  ([0,2] : List Nat).any (reserve m V x w j t G)

def caps (d : Nat) : List (Nat × Nat) :=
  (0,2*d)::(if 3≤d then [(d-1,4),(6,2*d-2)] else
    if 1≤d then [(6,2*d-2)] else [])

def after (m u x w y G : Nat) (ft : Nat × Nat) : Bool :=
  let f := ft.1
  let t := ft.2
  decide (f≤y) &&
  ((List.range (min 4 ((y-f)/5)+1)).any fun q =>
    let V := u-4*q
    decide (4*q ≤ u ∧ (q=0 ∨ 3*m<V+4)) && test m V x w (y-f-5*q) t G)

def run (N x w y d b : Nat) : Bool :=
  let u := 3*x+w+y-d-(if N=2 then 1 else 0)
  (caps d).any (after (payLimit N w d) u x w y ((N+2*x+b+2*y-4)/2))

abbrev Keys := List (Nat × Nat × Nat × Nat)

/-- A certificate at the least possible b suffices for all larger
values. After a failure we check every b, allowing a key from the
separately verified list to discharge any remaining case. -/
def row (keys : Keys) (N x w y d : Nat) : Bool :=
  let left := max w (32-(N+2*x+2*y))
  let right := if N≤4 then w else 106-N-2*y
  decide (right<left ∨ (N=3 ∧ y=0 ∧ w=0) ∨ 3*x+w+y<d+(if N=2 then 1 else 0)) ||
  run N x w y d left ||
  (List.range (right+1-left)).all fun i =>
    let b := left+i
    run N x w y d b || keys.contains (N,x,b,y)

def scan (keys : Keys) : Bool :=
  (List.range 105).all fun n =>
    let N := n+2
    (List.range ((106-N)/2+1)).all fun y =>
      (List.range (N+y+2)).all fun x =>
        decide (N=2 ∧ y+1<x) ||
        (List.range (y+(if N=2 then 1 else 0)-x+1)).all fun d =>
          (List.range (106-N-2*y+1)).all fun w => row keys N x w y d

end Tests

def Screened (keys : Tests.Keys) : Prop := Tests.scan keys = true

end HalfBound

