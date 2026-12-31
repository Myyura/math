import HalfBound.ExactGroupsRuntime

/- The stronger cost test and two enumerations. The first checks orders
8--15, except for the named lists at 8 and 9 and the narrow case from 10
on. The second checks the residual groups with no exceptions. -/
namespace HalfBound.Strict
open HalfBound.StackCert

def strictOK (ss : List (List Nat)) (h : List Nat) (c : Code) : Bool :=
  let s := c.result
  (decide (s.cost ≤ (h.length-6)/2) && s.degrees.isPerm h) || ss.contains h

def named : List (List Nat) :=
  [[7,7,7,3,3,3,3,3],[8,8,8,3,3,3,3,3,3],
   [8,8,7,4,3,3,3,3,3],[6,6,6,6,6,3,3,3,3]]

def exempt (h : List Nat) : Bool :=
  if h.length ≤ 9 then named.contains h else decide (h.length ≤ 2*(h.count 3/2)+5)

def visitLow (read : Nat → Nat × Code) (ss : List (List Nat)) :
    Nat → Nat → Nat → List Nat → Nat → Option Nat
  | 0, s, _, rev, i =>
    if s = 0 then
      let h := rev.reverse
      if exempt h then some i
      else
        let (j,c) := read i
        if strictOK ss h c then some j else none
    else some i
  | n+1, s, cap, rev, i =>
    let hi := min cap (s-3*n)
    let lo := max 3 ((s+n)/(n+1))
    (List.range (hi+1-lo)).foldlM (fun j k =>
      let d := hi-k
      visitLow read ss n (s-d) d (d::rev) j) i

def lowStep (ss : List (List Nat)) (s : ByteArray) (i p : Nat) :=
  visitLow (readOne p s) ss p (6*p-12) (p-1) [] i

def orders : List Nat := (List.range 8).map (·+8)

def checkLow (ss : List (List Nat)) (text : String) : Bool :=
  let s := text.toUTF8
  orders.foldlM (lowStep ss s) 0 == some s.size

def visitHigh (read : Nat → Nat × Code) (tail : List Nat) :
    Nat → Nat → Nat → List Nat → Nat → Option Nat
  | 0, s, _, rev, i =>
    if s = 0 then
      let (j,c) := read i
      if strictOK [] (rev.reverse ++ tail) c then some j else none
    else some i
  | n+1, s, cap, rev, i =>
    let hi := min cap (s-6*n)
    let lo := max 6 ((s+n)/(n+1))
    (List.range (hi+1-lo)).foldlM (fun j k =>
      let d := hi-k
      visitHigh read tail n (s-d) d (d::rev) j) i

def strictFamily (buf : ByteArray) (p a b c i : Nat) : Option Nat :=
  if a+b+c ≤ p ∧ 3*a+4*b+5*c+12 ≤ 6*p then
    visitHigh (readOne p buf) (lowTail a b c) (p-(a+b+c))
      (6*p-(3*a+4*b+5*c+12)) (p-1) [] i
  else some i

def strictGroup (buf : ByteArray) (i : Nat) (key : Key) : Option Nat :=
  let (N,x,b,y) := key
  let p := N+2*x+b+2*y
  parities.foldlM (fun j pair =>
    strictFamily buf p (2*x+pair.1) b (2*y+pair.2) j) i

def checkHigh (ks : List Key) (text : String) : Bool :=
  let s := text.toUTF8
  ks.foldlM (strictGroup s) 0 == some s.size

end HalfBound.Strict
