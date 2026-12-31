import Std

/-! Executable definitions for weighted-stack replay. This file uses
only Std so its native code can be built separately. The soundness
proof in ExactStripReplay refers directly to the definitions below. -/
namespace HalfBound.StackCert

structure Code where
  ab : Nat
  ac : Nat
  bc : Nat
  steps : List (Nat × Nat × Nat × Nat)
deriving Repr

structure State where
  a : Nat
  b : Nat
  c : Nat
  tail : List Nat
  cost : Nat
deriving Repr

def Code.initial (s : Code) : State :=
  ⟨s.ab+s.ac,s.ab+s.bc,s.ac+s.bc,[],s.ab-1+(s.ac-1)+(s.bc-1)⟩

def State.order (s : State) (p : Nat) : Nat × Nat × Nat :=
  match p with
  | 0 => (s.a,s.b,s.c)
  | 1 => (s.b,s.a,s.c)
  | 2 => (s.c,s.a,s.b)
  | 3 => (s.c,s.b,s.a)
  | 4 => (s.b,s.c,s.a)
  | _ => (s.a,s.c,s.b)

def step (s : State) (entry : Nat × Nat × Nat × Nat) : State :=
  let (p,x,y,z) := entry
  let (a,b,c) := s.order p
  ⟨b+y,c+z,x+y+z,(a+x)::s.tail,s.cost+(x-1)+(y-1)+(z-1)⟩

def Code.result (s : Code) : State := s.steps.foldl step s.initial
def State.degrees (s : State) : List Nat := s.a::s.b::s.c::s.tail

def verify (h : List Nat) (c : Code) : Bool :=
  let s := c.result
  decide (s.cost ≤ (h.length-4)/2) && s.degrees.isPerm h

abbrev Entry := Nat × Nat × Nat × Nat

@[inline] def byte (s : ByteArray) (i : Nat) : Nat :=
  if h : i < s.size then s[i].toNat - 33 else 0

private def smallEntries : Array Entry :=
  ((List.range 66).map fun k =>
    if k < 48 then (k/8,(k/4)%2,(k/2)%2,k%2)
    else
      let p := (k-48)/3
      match k%3 with
      | 0 => (p,2,1,1)
      | 1 => (p,1,2,1)
      | _ => (p,1,1,2)).toArray

def readSteps (s : ByteArray) : Nat → Nat → List Entry → Nat × List Entry
  | 0, i, out => (i,out.reverse)
  | n+1, i, out =>
    let k := byte s i
    if k<66 then readSteps s n (i+1) (smallEntries[k]!::out)
    else readSteps s n (i+4) ((k-66,byte s (i+1),byte s (i+2),byte s (i+3))::out)

def readOne (p : Nat) (s : ByteArray) (i : Nat) : Nat × Code :=
  let (j,steps) := readSteps s (p-3) (i+3) []
  (j,⟨byte s i,byte s (i+1),byte s (i+2),steps⟩)

private def readMany (p : Nat) (s : ByteArray) : Nat → Nat → List Code → List Code
  | 0, _, out => out.reverse
  | n+1, i, out =>
    if i≥s.size then out.reverse
    else
      let (j,c) := readOne p s i
      readMany p s n j (c::out)

/-- Each record begins with three weights. Each remaining vertex needs
at least one byte. The size bound supplies structural recursion fuel. -/
def fromPacked (p : Nat) (text : String) : List Code :=
  let s := text.toUTF8
  readMany p s (s.size / p) 0 []

/-- Depth-first traversal of the same decreasing lists as enumerate.
Only the reversed partial list and a byte offset are carried. Every
nonsymmetric leaf must consume a valid code before the next leaf. -/
def walk (read : Nat → Nat × Code) (skip : List Nat) :
    Nat → Nat → Nat → List Nat → Nat → Option Nat
  | 0, s, _, rev, i =>
    if s = 0 then
      let h := rev.reverse
      if h == skip then some i
      else
        let (j,c) := read i
        if verify h c then some j else none
    else some i
  | n+1, s, cap, rev, i =>
    let hi := min cap (s-3*n)
    let lo := max 3 ((s+n)/(n+1))
    (List.range (hi+1-lo)).foldlM (fun j k =>
      let d := hi-k
      walk read skip n (s-d) d (d::rev) j) i

def verifyStream (p : Nat) (text : String) : Bool :=
  let s := text.toUTF8
  let skip := (p-1)::(p-1)::(p-1)::List.replicate (p-3) 3
  walk (readOne p s) skip p (6*p-12) (p-1) [] 0 == some s.size

end HalfBound.StackCert


