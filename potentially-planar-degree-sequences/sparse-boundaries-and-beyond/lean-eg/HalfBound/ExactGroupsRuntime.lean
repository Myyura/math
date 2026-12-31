import HalfBound.ExactStackRuntime

/-! Depth-first verification for a list of grouped parameter values. -/
namespace HalfBound.StackCert

abbrev Key := Nat × Nat × Nat × Nat

/-- The first coordinate is the skeleton size after reserving the odd
three and the odd five. The other three are x, b and y, in that order. -/
def keyOf (h : List Nat) : Key :=
  (h.length-h.count 4-2*(h.count 3/2)-2*(h.count 5/2),h.count 3/2,h.count 4,h.count 5/2)

def walkHigh (read : Nat → Nat × Code) (tail : List Nat) :
    Nat → Nat → Nat → List Nat → Nat → Option Nat
  | 0, s, _, rev, i =>
    if s = 0 then
      let (j,c) := read i
      if verify (rev.reverse ++ tail) c then some j else none
    else some i
  | n+1, s, cap, rev, i =>
    let hi := min cap (s-6*n)
    let lo := max 6 ((s+n)/(n+1))
    (List.range (hi+1-lo)).foldlM (fun j k =>
      let d := hi-k
      walkHigh read tail n (s-d) d (d::rev) j) i

def lowTail (a b c : Nat) : List Nat :=
  List.replicate c 5 ++ List.replicate b 4 ++ List.replicate a 3

def familyStep (buf : ByteArray) (p a b c i : Nat) : Option Nat :=
  if a+b+c ≤ p ∧ 3*a+4*b+5*c+12 ≤ 6*p then
    walkHigh (readOne p buf) (lowTail a b c) (p-(a+b+c))
      (6*p-(3*a+4*b+5*c+12)) (p-1) [] i
  else some i

def parities : List (Nat × Nat) := [(0,0),(0,1),(1,0),(1,1)]

def groupStep (buf : ByteArray) (i : Nat) (key : Key) : Option Nat :=
  let (N,x,b,y) := key
  let p := N+2*x+b+2*y
  parities.foldlM (fun j pair =>
    familyStep buf p (2*x+pair.1) b (2*y+pair.2) j) i

def verifyGroups (keys : List Key) (text : String) : Bool :=
  let s := text.toUTF8
  keys.foldlM (groupStep s) 0 == some s.size

end HalfBound.StackCert

