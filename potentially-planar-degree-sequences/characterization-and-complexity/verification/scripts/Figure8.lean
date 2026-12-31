import WireSearch

/-! Local check of Figure 8 in the recognition paper.
From supporting/lean-wagner, run
    lake env lean ../verification/scripts/Figure8.lean
The example checks individual face transitions and recovery of the
labelled graph, without generating the catalogue. Names a,b,c,d are
0,1,2,3. The three colour slots are read cyclically, true for red.
An old open side ignores its colour slot. -/
namespace Figure8
open Recognition Recognition.QuotientDP

def abc : Triangle 4 := ⟨![0,1,2], ![true,true,false]⟩
def abd : Triangle 4 := ⟨![0,1,3], ![false,false,true]⟩
def acd (red : Bool) : Triangle 4 := ⟨![0,2,3], ![false,red,false]⟩
def bcd : Triangle 4 := ⟨![1,2,3], ![false,false,false]⟩

def target := [2,2,1,1]
def run (ts : List (Triangle 4)) : Option (WitnessTable.Entry 4) :=
  ts.foldlM (WitnessTable.step 4) (WitnessTable.init target)

def check (ts : List (Triangle 4)) (u : Nat) (R : List Nat) (activeNames : List (Fin 4)) :=
  (run ts).any fun e =>
    e.raw.faces == ts.length && e.raw.used == u && decide (e.raw.remaining = ↑R) &&
    (List.finRange 4).filter (active e.raw.pending) == activeNames

#guard check [abc] 3 target [0,1,2]
#guard check [abc,abd] 4 target [0,1,2,3]
#guard (run [abc,abd]).any fun e =>
  e.raw.sealed (0,1) && (List.finRange 4).map e.raw.current == target
#guard check [abc,abd,acd false] 4 [2,1,1] [1,2,3]
#guard (run [abc,abd,acd false]).any fun e =>
  let s := prune e.raw
  !(s.sealed (0,1)) && !(s.sealed (0,3)) &&
    s.pending (1,2) && s.pending (2,3) && s.pending (3,1)
#guard check [abc,abd,acd false,bcd] 4 [] []
#guard (run [abc,abd,acd false,bcd]).any fun e =>
  finished 4 e.raw && (LabelWitness.relabel (LabelWitness.redGraph e.past) target).any
    fun g => (WireSearch.edges g).map (fun (i,j) => (i.val,j.val)) == [(0,1),(0,3),(1,2)]

-- If cd is red, the final face would require three more copies of 2.
#guard check [abc,abd,acd true] 4 [2,1,1] [1,2,3]
#guard (run [abc,abd,acd true]).any fun e =>
  decide (released e.raw bcd = ↑([2,2,2] : List Nat))
#guard (run [abc,abd,acd true,bcd]).isNone

/-- Line 15 of Algorithm 1, pointwise on edges. The predicate "on"
checks both orientations of each side. -/
theorem toggled (s : State n) (t : Triangle n) (e : Side n) :
    opened s t e = true ↔
      (s.pending e = true ∧ on t e = false) ∨
      (s.pending e = false ∧ on t e = true) := by
  unfold opened
  cases s.pending e <;> cases on t e <;> decide

def openEdges (s : State 4) :=
  ((List.finRange 4).product (List.finRange 4)).filter fun (i,j) =>
     decide (i<j) && s.pending (i,j)
#guard (run [abc]).any fun e => openEdges e.raw == [(0,1),(0,2),(1,2)]
#guard (run [abc,abd]).any fun e => openEdges e.raw == [(0,2),(0,3),(1,2),(1,3)]
#guard (run [abc,abd,acd false]).any fun e => openEdges e.raw == [(1,2),(1,3),(2,3)]
#guard (run [abc,abd,acd false,bcd]).any fun e => (openEdges e.raw).isEmpty
#print axioms toggled
end Figure8
