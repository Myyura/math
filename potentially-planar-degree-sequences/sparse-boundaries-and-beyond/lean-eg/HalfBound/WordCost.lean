import StreamUpper
import Mathlib.Tactic.FinCases

/-! A straight-line word-operation model for the streaming algorithm.
Instructions read a register or a literal, compare, use a Boolean gate,
add/subtract, take a minimum or maximum, mask the low bit or shift by a
fixed amount. Comparisons and Boolean operations return 0 or 1. Costs
count tree nodes (no common-subexpression sharing). Every intermediate
natural is proved to fit a uniformly bounded word. -/
namespace SparseBoundary.StreamUpper.WordCost
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

inductive Op
  | plus | minus | lo | hi | eq | le | lt | both | either | twice | four | parity

def Op.run : Op → ℕ → ℕ → ℕ
  | .plus, a,b => a+b
  | .minus, a,b => a-b
  | .lo, a,b => min a b
  | .hi, a,b => max a b
  | .eq, a,b => if a == b then 1 else 0
  | .le, a,b => if a ≤ b then 1 else 0
  | .lt, a,b => if a < b then 1 else 0
  | .both, a,b => if a=1 ∧ b=1 then 1 else 0
  | .either, a,b => if a=1 ∨ b=1 then 1 else 0
  | .twice, a,_ => 2*a
  | .four, a,_ => 4*a
  | .parity, a,_ => a%2

inductive E
  | reg (i : Fin 10)
  | input
  | lit (k : ℕ)
  | gate (f : Op) (a b : E)

open E

def regs (s : State) : Fin 10 → ℕ :=
  ![s.c.n,s.c.total,s.c.ones,s.c.twos,s.c.threes,s.c.fours,s.c.fives,s.c.sixes,s.a,s.b]

def E.run (s : State) (x : ℕ) : E → ℕ
  | .reg i => regs s i
  | .input => x
  | .lit k => k
  | .gate f a b => f.run (a.run s x) (b.run s x)

def E.cost : E → ℕ
  | .gate _ a b => a.cost + b.cost + 1
  | _ => 1

/-- Static bound in multiples of the input-register capacity. -/
def E.factor : E → ℕ
  | .lit k => k+1
  | .gate .four a b => 4*a.factor + b.factor
  | .gate .twice a b => 2*a.factor + b.factor
  | .gate _ a b => a.factor + b.factor
  | _ => 1

/-- Includes both children of every gate, even a masked-off operand. -/
def E.fits (s : State) (x cap : ℕ) (e : E) : Prop :=
  e.run s x < cap ∧
  match e with
  | .gate _ a b => a.fits s x cap ∧ b.fits s x cap
  | _ => True

theorem regs_unpack {n : ℕ} (w : Bank n) (i : Fin 10) :
    regs (unpack w) i = (w i).val := by fin_cases i <;> rfl

private theorem factor_ok {n : ℕ} (w : Bank n) (x : ℕ) (hx : x < 2^bits n)
    (e : E) : ∀ cap, e.factor * 2^bits n ≤ cap →
    e.run (unpack w) x < e.factor * 2^bits n ∧ e.fits (unpack w) x cap := by
  have pos : 1 ≤ 2^bits n := Nat.one_le_pow _ _ (by decide)
  induction e with
  | input =>
    intro cap h; simp only [E.factor,E.run,E.fits,one_mul,and_true] at *; omega
  | reg i =>
    intro cap h
    have hlt := (w i).isLt
    simp only [E.factor,E.run,E.fits,one_mul,and_true,regs_unpack] at *
    omega
  | lit k =>
    intro cap h
    have bound := Nat.mul_le_mul_left (k+1) pos
    rw [Nat.mul_one] at bound
    simp only [E.factor,E.run,E.fits,and_true] at *
    omega
  | gate f a b ia ib =>
    intro cap h
    have ha : a.factor * 2^bits n ≤ cap := by
      cases f <;> simp only [E.factor,Nat.add_mul,Nat.mul_assoc] at h <;> omega
    have hb : b.factor * 2^bits n ≤ cap := by
      cases f <;> simp only [E.factor,Nat.add_mul,Nat.mul_assoc] at h <;> omega
    obtain ⟨av,af⟩ := ia cap ha
    obtain ⟨bv,bf⟩ := ib cap hb
    have val : (gate f a b).run (unpack w) x < (gate f a b).factor * 2^bits n := by
      cases f <;> simp only [E.run,Op.run,E.factor,Nat.add_mul,Nat.mul_assoc] <;>
        (try split) <;> omega
    exact ⟨val,by rw [E.fits]; exact ⟨lt_of_lt_of_le val h,af,bf⟩⟩

def next : Fin 10 → E :=
  let hit := fun i => gate .eq input (lit i)
  ![gate .plus (reg 0) (lit 1),gate .plus (reg 1) input,
    gate .plus (reg 2) (hit 1),gate .plus (reg 3) (hit 2),
    gate .plus (reg 4) (hit 3),gate .plus (reg 5) (hit 4),
    gate .plus (reg 6) (hit 5),gate .plus (reg 7) (hit 6),
    gate .hi (reg 8) input,gate .hi (reg 9) (gate .lo (reg 8) input)]

def transition {n : ℕ} (w : Bank n) (x : ℕ) : Bank n :=
  fun i => Fin.ofNat _ ((next i).run (unpack w) x)

theorem transition_eq {n : ℕ} (w : Bank n) (x : ℕ) :
    transition w x = update w x := by
  funext i
  fin_cases i <;> rfl

def nextCost : ℕ := ∑ i : Fin 10, (next i).cost

private def twice (a : E) := gate .twice a (lit 0)
private def four (a : E) := gate .four a (lit 0)
private def neg (a : E) := gate .eq (gate .eq a (lit 1)) (lit 0)
private def join := gate .both
private def alt := gate .either
private def cmp := gate .eq
private def plus := gate .plus

structure Fields where
  n : E
  total : E
  ones : E
  twos : E
  threes : E
  fours : E
  fives : E
  sixes : E

def Fields.run (t : Fields) (s : State) : Stats :=
  ⟨t.n.run s 0,t.total.run s 0,t.ones.run s 0,t.twos.run s 0,
    t.threes.run s 0,t.fours.run s 0,t.fives.run s 0,t.sixes.run s 0⟩

def literal (t : Stats) : Fields :=
  ⟨lit t.n,lit t.total,lit t.ones,lit t.twos,lit t.threes,lit t.fours,lit t.fives,lit t.sixes⟩

def seed (a : ℕ) (e : List ℕ) : Fields :=
  let u := stats e
  let k := reg 2
  let x := plus (lit a) k
  let count := fun c i => plus (lit c) (cmp x (lit i))
  ⟨plus (lit (u.n+1)) k,plus (plus (lit u.total) x) k,plus (count u.ones 1) k,
    count u.twos 2,count u.threes 3,count u.fours 4,count u.fives 5,count u.sixes 6⟩

theorem seed_eq (a : ℕ) (e : List ℕ) (s : State) :
    (seed a e).run s = seedStats a e s.c.ones := by
  unfold seedStats
  rw [stats_cons]
  rfl

def Fields.test (t : Fields) : E :=
  join (cmp (reg 0) t.n) (join (cmp (reg 1) t.total)
    (join (cmp (reg 2) t.ones) (join (cmp (reg 3) t.twos)
    (join (cmp (reg 4) t.threes) (join (cmp (reg 5) t.fours)
    (join (cmp (reg 6) t.fives) (cmp (reg 7) t.sixes)))))))


private theorem join_iff (s : State) (a b : E) :
    (join a b).run s 0 = 1 ↔ a.run s 0 = 1 ∧ b.run s 0 = 1 := by
  simp [join,E.run,Op.run]
private theorem alt_iff (s : State) (a b : E) :
    (alt a b).run s 0 = 1 ↔ a.run s 0 = 1 ∨ b.run s 0 = 1 := by
  simp [alt,E.run,Op.run]; tauto
private theorem neg_iff (s : State) (a : E) :
    (neg a).run s 0 = 1 ↔ ¬ a.run s 0 = 1 := by
  simp [neg,E.run,Op.run]

theorem test_iff (s : State) (t : Fields) :
    t.test.run s 0 = 1 ↔ s.c = t.run s := by
  simp only [Fields.test,join_iff,Stats.ext_iff,Fields.run]
  simp [cmp,E.run,Op.run,regs]

private def core : E := gate .minus (gate .minus (reg 0) (reg 2)) (reg 3)
private def vol : E := plus (reg 1) (twice (reg 2))
private def edge := alt (gate .le core (lit 2))
  (gate .le (plus vol (lit 12)) (plus (four (reg 0)) (twice core)))
private def cuts := join (cmp (gate .parity (reg 1) (lit 0)) (lit 0))
  (join (alt (cmp (reg 0) (lit 0)) (gate .le (plus (reg 8) (lit 1)) (reg 0)))
    (alt (gate .lt (reg 0) (lit 2))
      (gate .le (plus (plus (plus (plus (reg 8) (reg 9)) (gate .lo (lit 2) (reg 8)))
        (gate .lo (lit 2) (reg 9))) (reg 2)) (plus (lit 2) (twice (reg 0))))))

private def upper : E :=
  alt (cmp core (lit 5))
    (alt (join (cmp core (lit 6)) (cmp (reg 4) (lit 3)))
      (alt (alt (seed 5 [4,4,4,4,3]).test
               (alt (seed 6 [4,4,4,4,4,2]).test (seed 6 [5,5,3,3,3,3]).test))
           (alt (literal (stats [5,5,5,5,5,3,2,2])).test
               (alt (literal (stats [4,4,4,4,4,4,4])).test
                    (literal (stats [6,6,6,3,3,3,3,2])).test))))
private def lower : E := (literal (stats lowerException)).test
private def exactVol : E := cmp vol (four (reg 0))

def finalCheck := join (join edge cuts)
  (alt (join exactVol (neg upper)) (join (neg exactVol) (neg lower)))

private theorem upper_iff (s : State) : upper.run s 0 = 1 ↔ upperBad s.c = true := by
  simp only [upper,alt_iff,join_iff,test_iff,seed_eq,upperBad,decide_eq_true_eq]
  have h : ∀ t, (literal t).run s = t := by intro t; rfl
  simp only [h]
  simp [core,cmp,E.run,Op.run,regs,Stats.core]

private theorem lower_iff (s : State) : lower.run s 0 = 1 ↔ lowerBad s.c = true := by
  rw [lower,test_iff,lowerBad,decide_eq_true_eq]
  rfl

private theorem edge_iff (s : State) : edge.run s 0 = 1 ↔ edgeOK s.c = true := by
  simp only [edge,alt_iff,edgeOK,decide_eq_true_eq]
  simp [core,twice,four,vol,plus,E.run,Op.run,regs,Stats.core]

private theorem cuts_iff (s : State) : cuts.run s 0 = 1 ↔ passes s = true := by
  simp only [cuts,join_iff,alt_iff,passes,decide_eq_true_eq]
  simp [cmp,plus,twice,E.run,Op.run,regs]

private theorem vol_iff (s : State) :
    exactVol.run s 0 = 1 ↔ s.c.total + 2*s.c.ones = 4*s.c.n := by
  simp [exactVol,cmp,vol,plus,twice,four,E.run,Op.run,regs]

theorem final_eq (s : State) : finalCheck.run s 0 = 1 ↔ accept s = true := by
  simp only [finalCheck,join_iff,alt_iff,neg_iff,edge_iff,cuts_iff,upper_iff,lower_iff,
    vol_iff,accept,Bool.and_eq_true]
  by_cases h : s.c.total + 2*s.c.ones = 4*s.c.n <;> simp [h]

theorem final_size : finalCheck.cost = 481 ∧ finalCheck.factor ≤ 1024 := by decide +kernel

theorem step_size : nextCost = 44 ∧ ∀ i, (next i).factor ≤ 1024 := by
  constructor
  · decide +kernel
  · intro i; fin_cases i <;> decide

/-- Ten more bits than the register bank allow all intermediate
expressions to be evaluated without arithmetic overflow. -/
def width (n : ℕ) := n.log2 + 13

theorem all_gates {n : ℕ} (w : Bank n) (x : ℕ) (hx : x < 2^bits n)
    (e : E) (bound : e.factor ≤ 1024) :
    e.fits (unpack w) x (2^width n) := by
  apply (factor_ok w x hx e _ _).2
  rw [show width n = bits n + 10 by rfl,Nat.pow_add,Nat.mul_comm (2^bits n)]
  exact Nat.mul_le_mul_right _ bound

/-- Clock for the straight-line implementation. Initialize ten zero
registers, the length, and a loop index. Each iteration reads one input,
tests the loop guard and increments the index, evaluates the ten trees,
and writes the next bank (retaining the low register bits). The trace
records the running time externally, not in the machine state. -/
inductive Run (n : ℕ) : List ℕ → Bank n → ℕ → Prop
  | start : Run n [] (pack n init) 12
  | step {p : List ℕ} {w : Bank n} {k : ℕ} (x : ℕ) (prev : Run n p w k)
      (bound : x < 2^bits n)
      (safe : ∀ i, (next i).fits (unpack w) x (2^width n)) :
      Run n (p++[x]) (transition w x) (k+3+nextCost+10)

theorem run_of_execution {n : ℕ} {p : List ℕ} {w : Bank n} {k : ℕ}
    (h : Execution n p w k) : Run n p w (12 + 57*k) := by
  induction h with
  | start => exact .start
  | @push d w k x _ fits ih =>
    have run := Run.step x ih fits (fun i => all_gates w x fits (next i) (step_size.2 i))
    rw [transition_eq,step_size.1] at run
    rw [show 12+57*(k+1) = 12+57*k+3+44+10 by omega]
    exact run

/-- The last guard, result comparison and output add three operations
to the cost of the final expression. -/
def Decides (d : List ℕ) (out : Bool) (cost : ℕ) : Prop :=
  ∃ (w : Bank d.length) (k : ℕ), Run d.length d w k ∧
    finalCheck.fits (unpack w) 0 (2^width d.length) ∧
    out = decide (finalCheck.run (unpack w) 0 = 1) ∧ cost = k+finalCheck.cost+3

/-- Linear time for unsorted promised inputs. The number is a count in
the explicit word-instruction model above, not a wall-clock model for
the Lean interpreter. The transient expressions are fixed trees of at
most 481 nodes. Register-width truncation in the transition agrees with
the unbounded scan at every prefix by scan_prefix. -/
theorem linear_time (d : List ℕ) (pos : ∀ x ∈ d, 1 ≤ x)
    (sparse : d.sum + 2*d.count 1 ≤ 4*d.length) :
    Decides d (accept (unpack (scan d.length d))) (57*d.length+496) ∧
    (accept (unpack (scan d.length d)) = true ↔ Planaric d) := by
  obtain ⟨_,exec,correct⟩ := streaming_upper d pos sparse
  refine ⟨⟨_,_,run_of_execution exec,?_,?_,?_⟩,correct⟩
  · exact all_gates _ 0 (Nat.two_pow_pos _) _ final_size.2
  · apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, final_eq]
  · rw [final_size.1]; omega

end SparseBoundary.StreamUpper.WordCost

