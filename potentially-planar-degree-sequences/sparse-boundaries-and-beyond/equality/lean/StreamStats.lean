import StreamUpper

/-!
Seven persistent statistics suffice. Every exceptional list which
must be tested individually has the form A, B^r, L where r is
positive and L consists of ones, twos and threes. Removing L and
one maximum leaves r entries bounded by B with sum rB.
-/
namespace SparseBoundary.StreamStats
open StreamUpper

set_option maxHeartbeats 1200000

structure Summary where
  n : Nat
  total : Nat
  ones : Nat
  twos : Nat
  threes : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

def project (s : State) : Summary :=
  ⟨s.c.n,s.c.total,s.c.ones,s.c.twos,s.c.threes,s.a,s.b⟩

def push (s : Summary) (x : Nat) : Summary :=
  ⟨s.n+1,s.total+x,s.ones + if x==1 then 1 else 0,
    s.twos + if x==2 then 1 else 0,s.threes + if x==3 then 1 else 0,
    max s.a x,max s.b (min s.a x)⟩

def run (d : List Nat) := d.foldl push (project init)

theorem run_eq (d : List Nat) : run d = project (read d) := by
  have sim (s : State) : d.foldl push (project s) = project (d.foldl step s) := by
    induction d generalizing s with
    | nil => rfl
    | cons x d ih => exact ih (step s x)
  exact sim init

theorem run_perm {d e : List Nat} (p : d.Perm e) : run d = run e := by
  rw [run_eq,run_eq,read_perm p]

private theorem data_eq (d : List Nat) :
    run d = ⟨d.length,d.sum,d.count 1,d.count 2,d.count 3,(read d).a,(read d).b⟩ := by
  rw [run_eq,project,read_stats]; rfl

private theorem cap {B : Nat} {d : List Nat} (hi : ∀ x ∈ d, x ≤ B) :
    d.sum ≤ d.length * B ∧ (d.sum=d.length * B → d=List.replicate d.length B) := by
  induction d with
  | nil => simp
  | cons x d ih =>
    obtain ⟨bound,exactly⟩ := ih (fun _ h => hi _ (List.mem_cons_of_mem _ h))
    have := hi x (by simp)
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    refine ⟨by omega,fun h => ?_⟩
    rw [List.replicate_succ]
    exact congrArg₂ List.cons (by omega) (exactly (by omega))

private theorem tail_exact {d l : List Nat} {B r : Nat} (hi : ∀ x ∈ d, x ≤ B)
    (low : ∀ x ∈ l, 1≤x ∧ x≤3) (len : d.length = r+l.length)
    (vol : d.sum = r*B+l.sum)
    (counts : ∀ x : Nat, 1≤x → x≤3 → d.count x=l.count x) :
    d.Perm (l ++ List.replicate r B) := by
  induction l generalizing d with
  | nil =>
    simp at len vol
    have eq := (cap hi).2 (by rw [len,vol])
    rw [len] at eq
    rw [eq]; exact List.Perm.refl _
  | cons x l ih =>
    obtain ⟨hx,h3⟩ := low x (by simp)
    have mem : x∈d := List.count_pos_iff.mp (by
      rw [counts x hx h3]; exact List.count_pos_iff.mpr (by simp))
    have p := List.perm_cons_erase mem
    rw [p.length_eq,List.length_cons,List.length_cons] at len
    rw [p.sum_nat,List.sum_cons,List.sum_cons] at vol
    refine p.trans (List.Perm.cons x (ih (d:=d.erase x) ?_ ?_ (by omega) (by omega) ?_))
    · exact fun _ h => hi _ (List.mem_of_mem_erase h)
    · exact fun _ h => low _ (List.mem_cons_of_mem _ h)
    · intro y y1 y3
      have h := counts y y1 y3
      rw [p.count_eq,List.count_cons,List.count_cons] at h
      omega

def signature (A B r : Nat) (l : List Nat) : Summary :=
  ⟨r+l.length+1,A+(r*B+l.sum),l.count 1,l.count 2,l.count 3,A,B⟩

private theorem top {a b : Nat} {d : List Nat} (ab : b≤a) (hi : ∀ x ∈ d, x ≤ b) :
    (read (a::b::d)).a = a ∧ (read (a::b::d)).b = b := by
  have bound : (read d).b ≤ (read d).a ∧ (read d).a ≤ b := by
    clear ab
    induction d with
    | nil => change 0≤0 ∧ 0≤b; omega
    | cons x d ih =>
      have := ih (fun _ h => hi _ (List.mem_cons_of_mem _ h))
      have := hi x (by simp)
      rw [read_cons]
      simp only [step]; omega
  rw [read_cons,read_cons]
  simp only [step]; omega

private theorem shape {A B r : Nat} {l : List Nat} (ab : B≤A) (hb : 4≤B) (hr : 1≤r)
    (low : ∀ x∈l, 1≤x ∧ x≤3) :
    run (A::(List.replicate r B ++ l)) = signature A B r l := by
  have pair : (read (A::(List.replicate r B ++ l))).a=A ∧
      (read (A::(List.replicate r B ++ l))).b=B := by
    cases r with
    | zero => omega
    | succ k =>
      rw [List.replicate_succ,List.cons_append]
      apply top ab
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact le_of_eq (List.eq_of_mem_replicate h)
      · have := low _ h; omega
  rw [data_eq,pair.1,pair.2]
  simp [signature,List.count_replicate,
    show A≠1 by omega,show A≠2 by omega,show A≠3 by omega,show B≠1 by omega,
    show B≠2 by omega,show B≠3 by omega]

/-- The maximum and second maximum fix the constant high block after
the occurrences of 1, 2, 3 are accounted for. The input may be unsorted. -/
theorem rigid {A B r : Nat} {l d : List Nat} (ab : B≤A) (hb : 4≤B) (hr : 1≤r)
    (low : ∀ x∈l, 1≤x ∧ x≤3) :
    run d = signature A B r l ↔ d.Perm (A::(List.replicate r B ++ l)) := by
  refine ⟨fun h => ?_,fun p => (run_perm p).trans (shape ab hb hr low)⟩
  let rel := fun a b : Nat => decide (a ≥ b)
  let t := d.mergeSort rel
  have perm : d.Perm t := (List.mergeSort_perm d rel).symm
  have sort : t.Pairwise (· ≥ ·) := by
    simpa only [t,rel,decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := rel) (by simp [rel]; omega)
        (by simp [rel]; omega) d)
  rw [run_perm perm] at h
  apply perm.trans
  clear_value t
  rw [data_eq,signature,Summary.mk.injEq] at h
  obtain ⟨len,vol,c1,c2,c3,ha,hb'⟩ := h
  match t with
  | [] | [_] => simp at len <;> omega
  | a::b::u =>
    obtain ⟨ma,mb⟩ := two_largest sort
    have ae := ma.symm.trans ha
    have be := mb.symm.trans hb'
    subst a b
    apply List.Perm.cons
    apply List.Perm.trans _ List.perm_append_comm
    apply tail_exact
    · intro x hx
      rcases List.mem_cons.mp hx with e|m
      · exact le_of_eq e
      · exact List.rel_of_pairwise_cons sort.of_cons m
    · exact low
    · exact Nat.succ.inj len
    · exact Nat.add_left_cancel vol
    · intro x x1 x3
      rw [List.count_cons] at c1 c2 c3
      simp only [beq_iff_eq,ite_eq_right (show A≠1 by omega),
        ite_eq_right (show A≠2 by omega),ite_eq_right (show A≠3 by omega),Nat.add_zero] at c1 c2 c3
      rcases show x=1 ∨ x=2 ∨ x=3 by omega with rfl|rfl|rfl <;> assumption

/-- The variable number of leaves costs just a few additions.
Only the short constant lists in the decision test enter the computation. -/
def family (A B r : Nat) (l : List Nat) (k : Nat) : Summary :=
  ⟨r+(l.length+k)+1,(A+k)+(r*B+(l.sum+k)),l.count 1+k,l.count 2,l.count 3,A+k,B⟩

private theorem family_eq {A B r k : Nat} {l d : List Nat} (ab : B≤A) (hb : 4≤B)
    (hr : 1≤r) (low : ∀ x∈l, 1≤x ∧ x≤3) :
    run d = family A B r l k ↔ d.Perm (universals A (List.replicate r B ++ l) k) := by
  have lo (x : Nat) (hx : x∈l ++ List.replicate k 1) : 1≤x ∧ x≤3 := by
    rcases List.mem_append.mp hx with m|m
    · exact low x m
    · rw [List.eq_of_mem_replicate m]; decide
  have eq : family A B r l k = signature (A+k) B r (l ++ List.replicate k 1) := by
    simp [family,signature,List.count_replicate]
  rw [eq,rigid (by omega) hb hr lo,universals,List.append_assoc]

def high (s : Summary) := s.n - s.ones - s.twos

def upper (s : Summary) : Bool :=
  decide (high s = 5 ∨ (high s = 6 ∧ s.threes = 3) ∨
    (s = family 5 4 4 [3] s.ones ∨ s = family 6 4 5 [2] s.ones ∨
      s = family 6 5 2 [3,3,3,3] s.ones) ∨
    (s = signature 5 5 4 [3,2,2] ∨ s = signature 4 4 6 [] ∨
      s = signature 6 6 2 [3,3,3,3,2]))

def lower (s : Summary) : Bool := decide (s = signature 4 4 4 [2])

theorem upper_iff (d : List Nat) (pos : ∀ x ∈ d, 1≤x) :
    upper (run d) = true ↔ Exceptional d := by
  have core : high (run d) = highCount d := by
    rw [data_eq]; exact core_correct d pos
  have o : (run d).ones=d.count 1 := by rw [data_eq]
  have t : (run d).threes=d.count 3 := by rw [data_eq]
  rw [upper,decide_eq_true_eq,core,o,t]
  simp only [Exceptional,seeds,isolated,List.mem_cons,List.not_mem_nil,
    or_false,or_and_right,exists_or,exists_eq_left]
  rw [family_eq (A:=5) (B:=4) (r:=4) (l:=[3]) (by decide) (by decide) (by decide) (by decide),
      family_eq (A:=6) (B:=4) (r:=5) (l:=[2]) (by decide) (by decide) (by decide) (by decide),
      family_eq (A:=6) (B:=5) (r:=2) (l:=[3,3,3,3]) (by decide) (by decide) (by decide) (by decide),
      rigid (A:=5) (B:=5) (r:=4) (l:=[3,2,2]) (by decide) (by decide) (by decide) (by decide),
      rigid (A:=4) (B:=4) (r:=6) (l:=[]) (by decide) (by decide) (by decide) (by decide),
      rigid (A:=6) (B:=6) (r:=2) (l:=[3,3,3,3,2]) (by decide) (by decide) (by decide) (by decide)]
  rfl

theorem lower_iff (d : List Nat) : lower (run d) = true ↔ d.Perm lowerException := by
  rw [lower,decide_eq_true_eq]
  exact rigid (A:=4) (B:=4) (r:=4) (l:=[2]) (by decide) (by decide) (by decide) (by decide)

def test (s : Summary) : Bool :=
  decide (high s ≤ 2 ∨ s.total + 2*s.ones + 12 ≤ 4*s.n + 2*high s) &&
  decide (s.total % 2 = 0 ∧ (s.n = 0 ∨ s.a + 1 ≤ s.n) ∧
    (s.n < 2 ∨ s.a + s.b + min 2 s.a + min 2 s.b + s.ones ≤ 2 + 2*s.n)) &&
  !(if s.total + 2*s.ones = 4*s.n then upper s else lower s)

/-- The seven-register scan recognizes exactly the planaric inputs on
the positive sparse domain, including unsorted and nongraphic inputs. -/
theorem correct (d : List Nat) (pos : ∀ x ∈ d, 1≤x)
    (sparse : d.sum + 2*d.count 1 ≤ 4*d.length) :
    test (run d) = true ↔ Planaric d := by
  have u : upper (run d) = upperBad (read d).c := by
    rw [read_stats]; exact Bool.eq_iff_iff.mpr ((upper_iff d pos).trans (upperBad_iff d pos).symm)
  have l : lower (run d) = lowerBad (read d).c := by
    rw [read_stats]; exact Bool.eq_iff_iff.mpr ((lower_iff d).trans (lowerBad_iff d).symm)
  rw [test,u,l,run_eq]
  exact StreamUpper.correct d pos sparse

/-- The compact implementation stores exactly the seven retained fields. -/
abbrev Registers (n : Nat) := Fin 7 → Word n

def encode (n : Nat) (s : Summary) : Registers n :=
  ![Fin.ofNat _ s.n, Fin.ofNat _ s.total, Fin.ofNat _ s.ones,
    Fin.ofNat _ s.twos, Fin.ofNat _ s.threes, Fin.ofNat _ s.a, Fin.ofNat _ s.b]

def decode {n : Nat} (w : Registers n) : Summary :=
  ⟨w 0,w 1,w 2,w 3,w 4,w 5,w 6⟩

def next {n : Nat} (w : Registers n) (x : Nat) := encode n (push (decode w) x)

def scan7 (n : Nat) (d : List Nat) := d.foldl next (encode n (project init))

private def keep {n : Nat} (w : Bank n) : Registers n :=
  ![w 0,w 1,w 2,w 3,w 4,w 8,w 9]

private theorem scan7_eq (n : Nat) (d : List Nat) : scan7 n d = keep (scan n d) := by
  induction d using List.reverseRecOn with
  | nil => rfl
  | append_singleton d x ih =>
    rw [show scan7 n (d ++ [x]) = next (scan7 n d) x by
          simp only [scan7,List.foldl_append,List.foldl_cons,List.foldl_nil],
        show scan n (d ++ [x]) = update (scan n d) x by
          simp only [scan,List.foldl_append,List.foldl_cons,List.foldl_nil],ih]
    rfl

/-- No prefix overflows a persistent register. -/
theorem scan7_prefix {d p : List Nat} (h : p <+: d)
    (sparse : d.sum + 2*d.count 1 ≤ 4*d.length) :
    decode (scan7 d.length p) = run p := by
  rw [scan7_eq,run_eq,← scan_prefix h sparse]
  rfl

theorem streaming_seven (d : List Nat) (pos : ∀ x ∈ d, 1≤x)
    (sparse : d.sum + 2*d.count 1 ≤ 4*d.length) :
    Fintype.card (Registers d.length) = 2 ^ (7*(d.length.log2 + 3)) ∧
    (test (decode (scan7 d.length d)) = true ↔ Planaric d) := by
  refine ⟨?_,?_⟩
  · rw [Nat.mul_comm 7,Nat.pow_mul]
    exact (Fintype.card_fun (α := Fin 7) (β := Fin (2^(d.length.log2+3)))).trans (by simp)
  · rw [scan7_prefix (List.prefix_refl d) sparse]
    exact correct d pos sparse

#print axioms streaming_seven
end SparseBoundary.StreamStats
