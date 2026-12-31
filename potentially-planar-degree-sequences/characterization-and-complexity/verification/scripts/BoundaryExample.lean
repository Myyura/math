import WireSearch

/-! Finite checks for a triangular bipyramid with all edges red.
    From the existing supporting/lean-wagner directory, run
      lake env lean /absolute/path/to/BoundaryExample.lean
    The names a,b,c,x,y correspond to 0,1,2,3,4. The example calls only
    the actual labelled transition routine, without building a catalogue. -/
namespace BoundaryExample
open Recognition Recognition.QuotientDP

def red (i j k : Fin 5) : Triangle 5 := ⟨![i,j,k], ![true,true,true]⟩
def xab := red 3 0 1
def xbc := red 3 1 2
def yac := red 4 0 2
def xac := red 3 0 2
def aby := red 0 1 4
def bcy := red 1 2 4
def bxy := red 1 3 4

def target := [4,4,4,3,3]
def run (ts : List (Triangle 5)) : Option (WitnessTable.Entry 5) :=
  ts.foldlM (WitnessTable.step 6) (WitnessTable.init target)
def step3 := [xab,xbc,yac]
def step4 := step3 ++ [xac]
def step5 := step4 ++ [aby]
def step6 := step5 ++ [bcy]
def check (ts : List (Triangle 5)) (u : Nat) (R : List Nat) (activeNames : List (Fin 5)) :=
  (run ts).any fun e =>
    e.raw.faces == ts.length && e.raw.used == u && decide (e.raw.remaining = ↑R) &&
    (List.finRange 5).filter (active e.raw.pending) == activeNames
def sides := ((List.finRange 5).product (List.finRange 5)).filter fun (i,j) => decide (i<j)
def edges (f : Side 5 → Bool) := sides.filter f
def block (s : State 5) (e : Side 5) := sides.filter (s.blocks e)

#guard check [xab] 3 target [0,1,3]
#guard check [xab,xbc] 4 target [0,1,2,3]
#guard check step3 5 target [0,1,2,3,4]
#guard (run step3).any fun e =>
  (List.finRange 5).map e.raw.current == [4,3,4,3,2] &&
  edges e.raw.pending == [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(2,4)] &&
  edges e.raw.sealed == [(1,3)]
#guard (run step3).any fun e =>
  block e.raw (0,1) == [(0,1),(0,3),(1,2),(2,3)] &&
  block e.raw (0,2) == [(0,2),(0,4),(2,4)]
-- bxy attempts a third use of bx. A second yac would seal off its own
-- component before the last step, even though open edges elsewhere remain.
#guard (run (step3 ++ [bxy])).isNone
#guard (run (step3 ++ [yac])).isNone
#guard (run step3).any fun e =>
  decide (released e.raw xac = ↑([3] : List Nat))
#guard check step4 5 [4,4,4,3] [0,1,2,4]
#guard (run step4).any fun e =>
  let s := prune e.raw
  (List.finRange 5).map s.current == [4,3,4,0,2] &&
  edges s.pending == [(0,1),(0,4),(1,2),(2,4)] &&
  edges s.sealed == [(0,2)] &&
  block s (0,1) == edges s.pending
#guard check step5 5 [4,4,3] [1,2,4]
#guard (run step5).any fun e =>
  edges e.raw.pending == [(1,2),(1,4),(2,4)]
#guard check step6 5 [] []
#guard (run step6).any fun e =>
  finished 6 e.raw && edges e.raw.pending == [] &&
  (LabelWitness.relabel (LabelWitness.redGraph e.past) target).any
    fun g => (WireSearch.edges g).length == 9
end BoundaryExample
