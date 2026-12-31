import BoundaryCorollaries

/-! A deterministic streaming recognizer. All data consumed by the decision
procedure are contained in ten natural-number registers. Sorting is confined
to the proof of the prefix criterion. -/
namespace SparseBoundary.StreamUpper
open ErdosGallai

@[ext] structure Stats where
  n : Nat
  total : Nat
  ones : Nat
  twos : Nat
  threes : Nat
  fours : Nat
  fives : Nat
  sixes : Nat
  deriving DecidableEq

@[ext] structure State where
  c : Stats
  a : Nat
  b : Nat
  deriving DecidableEq

def Stats.add (s : Stats) (x : Nat) : Stats :=
  ⟨s.n + 1, s.total + x, s.ones + if x == 1 then 1 else 0,
    s.twos + if x == 2 then 1 else 0, s.threes + if x == 3 then 1 else 0,
    s.fours + if x == 4 then 1 else 0, s.fives + if x == 5 then 1 else 0,
    s.sixes + if x == 6 then 1 else 0⟩

def init : State := ⟨⟨0,0,0,0,0,0,0,0⟩,0,0⟩

def step (s : State) (x : Nat) : State :=
  ⟨s.c.add x, max s.a x, max s.b (min s.a x)⟩

def read (d : List Nat) : State := d.foldl step init

theorem read_append (d e : List Nat) : read (d ++ e) = e.foldl step (read d) :=
  List.foldl_append

private instance : RightCommutative step := by
  constructor
  intro s x y
  ext <;> simp only [step, Stats.add] <;> omega

theorem read_perm {d e : List Nat} (p : d.Perm e) : read d = read e :=
  p.foldl_eq _

theorem read_cons (x : Nat) (d : List Nat) : read (x::d) = step (read d) x := by
  change read ([x] ++ d) = _
  rw [read_perm (List.perm_append_comm (l₁ := [x]) (l₂ := d)), read_append]
  rfl

def stats (d : List Nat) : Stats :=
  ⟨d.length,d.sum,d.count 1,d.count 2,d.count 3,d.count 4,d.count 5,d.count 6⟩

theorem stats_cons (x : Nat) (d : List Nat) :
    stats (x::d) = (stats d).add x := by
  simp only [stats, Stats.add, List.length_cons, List.sum_cons, List.count_cons,
    Nat.add_comm x]

theorem read_stats (d : List Nat) : (read d).c = stats d := by
  induction d with
  | nil => rfl
  | cons x d ih => simp only [read_cons, step, ih, stats_cons]

theorem stats_perm {d e : List Nat} (p : d.Perm e) : stats d = stats e := by
  rw [← read_stats, ← read_stats, read_perm p]

def Stats.core (s : Stats) := s.n - s.ones - s.twos

theorem core_correct (d : List Nat) (pos : ∀ x ∈ d, 1 ≤ x) :
    (stats d).core = highCount d := by
  have eq : highCount d + d.count 1 + d.count 2 = d.length := by
    unfold highCount
    induction d with
    | nil => rfl
    | cons x d ih =>
      have hx := pos x (by simp)
      have := ih (fun _ h => pos _ (List.mem_cons_of_mem x h))
      simp only [List.countP_cons,List.count_cons,List.length_cons,beq_iff_eq,decide_eq_true_eq]
      split_ifs <;> omega
  simp only [stats, Stats.core]
  omega

private def Rigid (e : List Nat) := ∀ d, stats d = stats e → d.Perm e

private theorem Rigid.perm {e f : List Nat} (h : Rigid e) (p : e.Perm f) : Rigid f := by
  exact fun d hd => (h d (hd.trans (stats_perm p.symm))).trans p

private theorem rigid_nil : Rigid [] := by
  intro d hd
  have eq : d.length = 0 := congrArg Stats.n hd
  rw [List.length_eq_zero_iff.mp eq]

private theorem rigid_singleton (a : Nat) : Rigid [a] := by
  intro d hd
  have eq : d.length = 1 := congrArg Stats.n hd
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp eq
  have : [x].sum = [a].sum := congrArg Stats.total hd
  simp at this
  rw [this]

private theorem Rigid.cons {e : List Nat} (h : Rigid e) (a : Nat) (lo : 1 ≤ a)
    (hi : a ≤ 6) : Rigid (a :: e) := by
  intro d hd
  have present : a ∈ d := by
    apply List.count_pos_iff.mp
    have he := List.count_pos_iff.mpr (show a ∈ a::e by simp)
    have eq : d.count a = (a::e).count a := by
      rcases show a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 by omega with
        rfl|rfl|rfl|rfl|rfl|rfl
      · exact congrArg Stats.ones hd
      · exact congrArg Stats.twos hd
      · exact congrArg Stats.threes hd
      · exact congrArg Stats.fours hd
      · exact congrArg Stats.fives hd
      · exact congrArg Stats.sixes hd
    exact eq.symm ▸ he
  have pp := List.perm_cons_erase present
  apply pp.trans
  apply List.Perm.cons a
  apply h
  rw [stats_perm pp,stats_cons,stats_cons] at hd
  simp only [Stats.add,Stats.mk.injEq, Nat.add_right_cancel_iff] at hd
  exact Stats.ext hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1
    hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2

private theorem rigid_small (e : List Nat) (small : ∀ x ∈ e, 1 ≤ x ∧ x ≤ 6)
    {d : List Nat} (h : Rigid d) : Rigid (e ++ d) := by
  induction e with
  | nil => exact h
  | cons x e ih =>
    have hx := small x (by simp)
    exact (ih (fun _ h => small _ (List.mem_cons_of_mem _ h))).cons _ hx.1 hx.2

private theorem rigid_seed (a : Nat) (e : List Nat) (small : ∀ x ∈ e, 1 ≤ x ∧ x ≤ 6)
    (k : Nat) : Rigid (universals a e k) := by
  let w := e ++ List.replicate k 1
  have ok (x) (hx : x ∈ w) : 1 ≤ x ∧ x ≤ 6 := by
    rcases List.mem_append.mp hx with he | ho
    · exact small x he
    · rw [List.eq_of_mem_replicate ho]; decide
  exact (rigid_small w ok (rigid_singleton (a+k))).perm List.perm_append_comm

private theorem rigid_match {d e : List Nat} (h : Rigid e) :
    stats d = stats e ↔ d.Perm e := ⟨h d, stats_perm⟩

/-- The variable block of ones is handled arithmetically. The finite list
arguments of this operation are all fixed at compile time. -/
def seedStats (a : Nat) (e : List Nat) (k : Nat) : Stats :=
  let t := stats ((a + k)::e)
  { t with n := t.n + k, total := t.total + k, ones := t.ones + k }

theorem seedStats_spec (a : Nat) (e : List Nat) (k : Nat) :
    seedStats a e k = stats (universals a e k) := by
  ext <;> simp [seedStats,stats,universals,List.count_replicate,List.count_cons] <;> omega

/-- Comparisons in the upper and lower classification involve only a
fixed number of arithmetic operations. -/
def upperBad (s : Stats) : Bool :=
  decide (s.core = 5 ∨ (s.core = 6 ∧ s.threes = 3) ∨
    (s = seedStats 5 [4,4,4,4,3] s.ones ∨ s = seedStats 6 [4,4,4,4,4,2] s.ones ∨
      s = seedStats 6 [5,5,3,3,3,3] s.ones) ∨
    (s = stats [5,5,5,5,5,3,2,2] ∨ s = stats [4,4,4,4,4,4,4] ∨
      s = stats [6,6,6,3,3,3,3,2]))

def lowerBad (s : Stats) : Bool := decide (s = stats lowerException)

theorem upperBad_iff (d : List Nat) (pos : ∀ x ∈ d, 1 ≤ x) :
    upperBad (stats d) = true ↔ Exceptional d := by
  unfold upperBad
  rw [decide_eq_true_eq, core_correct d pos]
  simp only [seedStats_spec, Exceptional, seeds, isolated, List.mem_cons, List.not_mem_nil,
    or_false, or_and_right, exists_or, exists_eq_left]
  have fixed (e : List Nat) (small : ∀ x ∈ e, 1 ≤ x ∧ x ≤ 6) : Rigid e := by
    simpa using rigid_small e small rigid_nil
  rw [rigid_match (rigid_seed 5 [4,4,4,4,3] (by decide) _),
      rigid_match (rigid_seed 6 [4,4,4,4,4,2] (by decide) _),
      rigid_match (rigid_seed 6 [5,5,3,3,3,3] (by decide) _),
      rigid_match (fixed [5,5,5,5,5,3,2,2] (by decide)),
      rigid_match (fixed [4,4,4,4,4,4,4] (by decide)),
      rigid_match (fixed [6,6,6,3,3,3,3,2] (by decide))]
  rfl

theorem lowerBad_iff (d : List Nat) : lowerBad (stats d) = true ↔ d.Perm lowerException := by
  rw [lowerBad, decide_eq_true_eq]
  apply rigid_match
  simpa using rigid_small lowerException (by decide) rigid_nil

private theorem top_bound {d : List Nat} {m : Nat} (bound : ∀ x ∈ d, x ≤ m) :
    (read d).b ≤ (read d).a ∧ (read d).a ≤ m := by
  induction d with
  | nil => change 0 ≤ 0 ∧ 0 ≤ m; omega
  | cons x d ih =>
    have hx := bound x (by simp)
    obtain ⟨hle,ha⟩ := ih (fun _ h => bound _ (List.mem_cons_of_mem x h))
    rw [read_cons]
    simp only [step]
    omega

theorem two_largest {a b : Nat} {d : List Nat} (sort : (a::b::d).Pairwise (· ≥ ·)) :
    (read (a::b::d)).a = a ∧ (read (a::b::d)).b = b := by
  have bound : ∀ x ∈ d, x ≤ b := fun _ hx => List.rel_of_pairwise_cons sort.of_cons hx
  obtain ⟨hle,ha⟩ := top_bound bound
  have ba : b ≤ a := List.rel_of_pairwise_cons sort (by simp)
  rw [read_cons,read_cons]
  simp only [step]
  omega

/-- The whole final test. -/
def passes (s : State) : Bool :=
  decide (s.c.total % 2 = 0 ∧
    (s.c.n = 0 ∨ s.a + 1 ≤ s.c.n) ∧
    (s.c.n < 2 ∨ s.a + s.b + min 2 s.a + min 2 s.b + s.c.ones ≤ 2 + 2*s.c.n))

def edgeOK (s : Stats) : Bool :=
  decide (s.core ≤ 2 ∨ s.total + 2*s.ones + 12 ≤ 4*s.n + 2*s.core)

def accept (s : State) : Bool :=
  edgeOK s.c && passes s &&
    !(if s.c.total + 2*s.c.ones = 4*s.c.n then upperBad s.c else lowerBad s.c)

private theorem capped_one (d : List Nat) (pos : ∀ x ∈ d, 1 ≤ x) :
    (d.map (min 1)).sum = d.length := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    have hi := ih (fun _ h => pos _ (List.mem_cons_of_mem x h))
    simp only [List.map_cons, List.sum_cons, Nat.min_eq_left (pos x (by simp)), hi, List.length_cons]
    omega

private theorem capped_two (d : List Nat) (pos : ∀ x ∈ d, 1 ≤ x) :
    (d.map (min 2)).sum + d.count 1 = 2*d.length := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    have hi := ih (fun _ h => pos _ (List.mem_cons_of_mem x h))
    have hx := pos x (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons,List.count_cons,beq_iff_eq]
    split_ifs <;> omega

private def Check (d : List Nat) (k : Nat) : Prop :=
  (d.take k).sum ≤ k*(k-1) + ((d.drop k).map (min k)).sum

private theorem first_two_iff (d : List Nat) (sort : d.Pairwise (· ≥ ·))
    (pos : ∀ x ∈ d, 1 ≤ x) :
    passes (read d) = true ↔
    d.sum % 2 = 0 ∧ (1 ≤ d.length → Check d 1) ∧ (2 ≤ d.length → Check d 2) := by
  rw [passes,decide_eq_true_eq,read_stats]
  match d with
  | [] => simp [stats]
  | [a] =>
    simp [stats,step,read,init,Check]
  | a::b::d =>
    obtain ⟨ha,hb⟩ := two_largest sort
    rw [ha,hb]
    have h1 := capped_one (b::d) (fun _ h => pos _ (List.mem_cons_of_mem a h))
    have h2 := capped_two (a::b::d) pos
    simp only [List.length_cons, List.map_cons, List.sum_cons] at h2
    simp only [stats,Check,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
      List.sum_cons,List.sum_nil,List.length_cons]
    simp only [List.length_cons,List.map_cons,List.sum_cons] at h1 ⊢
    omega

private theorem tail_bound (d : List Nat) (pos : ∀ x ∈ d, 1 ≤ x)
    (k : Nat) (hk : 3 ≤ k) :
    4*d.length + 2*highCount d ≤ d.sum + (d.map (min k)).sum + 2*d.count 1 := by
  unfold highCount
  induction d with
  | nil => simp
  | cons x d ih =>
    have hi := ih (fun _ h => pos _ (List.mem_cons_of_mem x h))
    have hx := pos x (by simp)
    simp only [List.countP_cons,List.count_cons,List.length_cons,List.map_cons,
      List.sum_cons,beq_iff_eq,decide_eq_true_eq]
    split_ifs <;> omega

private theorem quad (k : Nat) (hk : 3 ≤ k) : 6*k ≤ k*(k-1) + 12 := by
  by_cases seven : 7 ≤ k
  · have := Nat.mul_le_mul_left k (show 6 ≤ k-1 by omega)
    rw [Nat.mul_comm k 6] at this
    omega
  rcases show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega with rfl | rfl | rfl | rfl <;> decide

/-- In the presence of at least three core entries, the passed edge
test and the tail estimate give every remaining Erdős–Gallai inequality. -/
private theorem long_prefix (d : List Nat) (pos : ∀ x ∈ d, 1 ≤ x)
    (bound : d.sum + 2*d.count 1 + 12 ≤ 4*d.length + 2*highCount d)
    (k : Nat) (hk : 3 ≤ k) (le : k ≤ d.length) : Check d k := by
  let l := d.take k
  let t := d.drop k
  have split : l ++ t = d := List.take_append_drop k d
  have len : l.length = k := by simp [l,le]
  have cap : highCount l ≤ l.length := List.countP_le_length
  have count : highCount d = highCount l + highCount t := by
    rw [← split,highCount,List.countP_append]
    rfl
  have b := tail_bound t (fun _ h => pos _ (split ▸ List.mem_append_right l h)) k hk
  have q := quad k hk
  rw [count,← split,List.sum_append,List.count_append,List.length_append] at bound
  change l.sum ≤ k*(k-1) + (t.map (min k)).sum
  omega

private theorem few_core_tail {a b : Nat} {d : List Nat}
    (sort : (a::b::d).Pairwise (· ≥ ·)) (few : highCount (a::b::d) ≤ 2) :
    ∀ x ∈ d, x ≤ 2 := by
  intro x hx
  by_contra! big
  have hb : 3 ≤ b := le_trans big (List.rel_of_pairwise_cons sort.of_cons hx)
  have ha : 3 ≤ a := le_trans hb (List.rel_of_pairwise_cons sort (by simp))
  have hp : 0 < highCount d := List.countP_pos_iff.mpr ⟨x,hx,by simp; omega⟩
  simp only [highCount,List.countP_cons,decide_eq_true_eq,ite_eq_left ha,ite_eq_left hb] at few hp
  omega

private theorem map_exact (d : List Nat) {k : Nat} (small : ∀ x ∈ d, x ≤ k) :
    d.map (min k) = d := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    rw [List.map_cons,Nat.min_eq_right (small x (by simp)),
      ih (fun _ h => small _ (List.mem_cons_of_mem _ h))]

private theorem all_two_sum (d : List Nat) (small : ∀ x ∈ d, x ≤ 2) :
    d.sum ≤ 2*d.length := by
  induction d with
  | nil => simp
  | cons x d ih =>
    have := small x (by simp)
    have := ih (fun _ h => small _ (List.mem_cons_of_mem x h))
    simp only [List.sum_cons,List.length_cons]
    omega

private theorem long_few (d : List Nat) (sort : d.Pairwise (· ≥ ·))
    (few : highCount d ≤ 2) (cut : 2 ≤ d.length → Check d 2)
    (k : Nat) (hk : 3 ≤ k) (le : k ≤ d.length) : Check d k := by
  match d with
  | [] | [_] => simp at le; omega
  | a::b::d =>
    have small := few_core_tail sort few
    have h2 := cut (by simp)
    simp only [Check,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
      List.sum_cons,List.sum_nil,map_exact d small] at h2
    obtain ⟨t,rfl⟩ : ∃ t, k = t+2 := ⟨k-2, by omega⟩
    have cap := all_two_sum (d.take t) (fun _ h => small _ (List.mem_of_mem_take h))
    have sz : (d.take t).length ≤ t := by simp
    have hu : (d.take t).sum + (d.drop t).sum = d.sum := by
      rw [←List.sum_append,List.take_append_drop]
    have ku : ∀ x ∈ d.drop t, x ≤ t+2 :=
      fun _ h => le_trans (small _ (List.mem_of_mem_drop h)) (by omega)
    have mul := Nat.mul_le_mul_left t (show 1 ≤ t by omega)
    rw [Nat.mul_one] at mul
    simp only [Check,List.take_succ_cons,List.drop_succ_cons,
      List.sum_cons,map_exact _ ku,show t+2-1=t+1 by omega,Nat.add_mul,Nat.mul_add,
      Nat.mul_one]
    omega

theorem graphic_of_passes_sorted {d : List Nat} (sort : d.Pairwise (· ≥ ·))
    (pos : ∀ x ∈ d, 1 ≤ x) (edge : edgeOK (stats d) = true)
    (ok : passes (read d) = true) : Graphic d := by
  obtain ⟨ev,h1,h2⟩ := (first_two_iff d sort pos).mp ok
  apply graphic_of_eg sort
  refine ⟨ev,?_⟩
  intro k le
  by_cases short : k < 3
  · rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl|rfl|rfl
    · simp
    · exact h1 le
    · exact h2 le
  rw [edgeOK,decide_eq_true_eq,core_correct d pos] at edge
  rcases edge with few|bound
  · exact long_few d sort few h2 k (by omega) le
  · exact long_prefix d pos bound k (by omega) le

/-- On inputs surviving the planar edge test only the first two
Erdős–Gallai inequalities are needed. The stream need not be sorted. -/
theorem graphic_iff_passes (d : List Nat) (pos : ∀ x ∈ d, 1 ≤ x)
    (edge : edgeOK (stats d) = true) : Graphic d ↔ passes (read d) = true := by
  let rel := fun a b : Nat => decide (a ≥ b)
  let t := d.mergeSort rel
  have perm : d.Perm t := (List.mergeSort_perm d rel).symm
  have sort : t.Pairwise (· ≥ ·) := by
    simpa only [t,rel,decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := rel) (by simp [rel]; omega)
        (by simp [rel]; omega) d)
  have tp : ∀ x ∈ t, 1 ≤ x := fun x hx => pos x (perm.mem_iff.mpr hx)
  rw [stats_perm perm] at edge
  rw [graphic_perm perm,read_perm perm]
  constructor
  · intro g
    obtain ⟨ev,all⟩ := eg_of_graphic g
    exact (first_two_iff t sort tp).mpr ⟨ev,all 1,all 2⟩
  · exact graphic_of_passes_sorted sort tp edge

private theorem short_core_bound {d : List Nat} (pos : ∀ x ∈ d, 1 ≤ x)
    (hg : Graphic d) (lo : 3 ≤ highCount d) (hi : highCount d ≤ 4) :
    d.sum + 2*d.count 1 + 12 ≤ 4*d.length + 2*highCount d := by
  obtain ⟨h,t,core,pm⟩ := normalize_positive d pos
  have p : highCount d = h.length := by
    exact (pm.countP_eq (fun x => decide (3≤x))).trans (high_profile core.2 _ _)
  have cut := (eg_of_graphic ((graphic_perm pm).mp hg)).2 h.length (by simp [profile])
  have len := pm.length_eq
  have vol := pm.sum_nat
  simp only [profile,List.take_left,List.drop_left] at cut
  simp only [profile,List.sum_append,List.sum_replicate_nat,List.length_append,
    List.length_replicate] at len vol
  rcases show h.length = 3 ∨ h.length = 4 by omega with h3 | h4
  · simp [h3] at cut; omega
  · simp [h4] at cut; omega

/-- For three or four core vertices use their simple-graph edge cap.
For five the only extra rejection is the forced clique on the upper layer.
For six or more the promise implies the test automatically. -/
theorem planar_passes_edge {d : List Nat} (pos : ∀ x ∈ d, 1 ≤ x)
    (sparse : d.sum + 2*d.count 1 ≤ 4*d.length) (pl : Planaric d) :
    edgeOK (stats d) = true := by
  rw [edgeOK,decide_eq_true_eq,core_correct d pos]
  simp only [stats]
  by_cases small : highCount d ≤ 2
  · exact Or.inl small
  right
  have hg := planaric_graphic pl
  by_cases four : highCount d ≤ 4
  · exact short_core_bound pos hg (by omega) four
  by_contra! neg
  have even := (eg_of_graphic hg).1
  have ne : d ≠ [] := by intro e; simp [e,highCount] at four
  have bad : Exceptional d := Or.inl (by omega)
  exact (second_boundary_invariant d ne pos hg (by omega)).mpr bad pl

private theorem classify {d : List Nat} (pos : ∀ x ∈ d, 1 ≤ x)
    (sparse : d.sum + 2*d.count 1 ≤ 4*d.length) (hg : Graphic d) :
    (!(if (stats d).total + 2*(stats d).ones = 4*(stats d).n
      then upperBad (stats d) else lowerBad (stats d))) = true ↔ Planaric d := by
  by_cases eq : d.sum + 2*d.count 1 = 4*d.length
  · have test : (stats d).total + 2*(stats d).ones = 4*(stats d).n := eq
    rw [ite_eq_left test,Bool.not_eq_true',← Bool.not_eq_true,upperBad_iff d pos]
    have allpos : d.filter (· != 0) = d := by
      apply List.filter_eq_self.mpr
      intro x hx
      have := pos x hx
      simp; omega
    have h := second_with_isolates d hg
    dsimp only at h
    rw [allpos] at h
    exact (h eq).not.symm.trans not_not
  · have test : ¬ (stats d).total + 2*(stats d).ones = 4*(stats d).n := eq
    rw [ite_eq_right test,Bool.not_eq_true',← Bool.not_eq_true,lowerBad_iff d]
    have even := (eg_of_graphic hg).1
    have ne : d ≠ [] := by intro e; simp [e] at eq
    exact (first_boundary d ne pos hg (by omega)).symm

/-- The exact, executable one-pass test on the domain of Theorem 3.1.
No graphicality, ordering or nonemptiness assumptions. -/
theorem correct (d : List Nat) (pos : ∀ x ∈ d, 1 ≤ x)
    (sparse : d.sum + 2*d.count 1 ≤ 4*d.length) :
    accept (read d) = true ↔ Planaric d := by
  unfold accept
  rw [read_stats,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨edge,ok⟩,good⟩
    have hg := (graphic_iff_passes d pos edge).mpr ok
    exact (classify pos sparse hg).mp good
  · intro pl
    have hg := planaric_graphic pl
    have edge := planar_passes_edge pos sparse pl
    exact ⟨⟨edge,(graphic_iff_passes d pos edge).mp hg⟩,(classify pos sparse hg).mpr pl⟩

/-- Exact space accounting. Three extra bits suffice for the persistent
registers, including the running sum. -/
def bits (n : Nat) := n.log2 + 3
abbrev Word (n : Nat) := Fin (2 ^ bits n)
abbrev Bank (n : Nat) := Fin 10 → Word n

theorem bank_size (n : Nat) : Fintype.card (Bank n) = 2 ^ (10 * (n.log2 + 3)) := by
  rw [Nat.mul_comm 10, Nat.pow_mul]
  exact (Fintype.card_fun (α := Fin 10) (β := Fin (2^(n.log2+3)))).trans (by simp)

def pack (n : Nat) (s : State) : Bank n :=
  ![Fin.ofNat _ s.c.n, Fin.ofNat _ s.c.total, Fin.ofNat _ s.c.ones,
    Fin.ofNat _ s.c.twos, Fin.ofNat _ s.c.threes, Fin.ofNat _ s.c.fours,
    Fin.ofNat _ s.c.fives, Fin.ofNat _ s.c.sixes, Fin.ofNat _ s.a, Fin.ofNat _ s.b]

def unpack {n : Nat} (w : Bank n) : State :=
  ⟨⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7⟩, w 8, w 9⟩

theorem enough_bits (n : Nat) : 4*n < 2 ^ bits n := by
  have h : n < 2^(n.log2+1) := Nat.lt_log2_self
  rw [bits,show n.log2+3=(n.log2+1)+2 by omega,Nat.pow_add]
  omega

theorem unpack_pack (n : Nat) (d : List Nat) (len : d.length ≤ n) (vol : d.sum ≤ 4*n) :
    unpack (pack n (read d)) = read d := by
  have ha := top_bound (d := d) (m := d.sum) (fun _ h => List.le_sum_of_mem h)
  have cap := enough_bits n
  have lim (j : Nat) : d.count j < 2 ^ bits n :=
    lt_of_le_of_lt List.count_le_length (by omega)
  apply State.ext
  · rw [show (unpack (pack n (read d))).c =
      ⟨(Fin.ofNat (2^bits n) (read d).c.n).val, (Fin.ofNat (2^bits n) (read d).c.total).val,
       (Fin.ofNat (2^bits n) (read d).c.ones).val, (Fin.ofNat (2^bits n) (read d).c.twos).val,
       (Fin.ofNat (2^bits n) (read d).c.threes).val, (Fin.ofNat (2^bits n) (read d).c.fours).val,
       (Fin.ofNat (2^bits n) (read d).c.fives).val, (Fin.ofNat (2^bits n) (read d).c.sixes).val⟩
       by rfl, read_stats]
    simp only [Fin.val_ofNat,stats, Nat.mod_eq_of_lt (lim _),
      Nat.mod_eq_of_lt (show d.length < 2^bits n by omega),
      Nat.mod_eq_of_lt (show d.sum < 2^bits n by omega)]
  · change (Fin.ofNat (2^bits n) (read d).a).val = _
    rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change (Fin.ofNat (2^bits n) (read d).b).val = _
    rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]

def update {n : Nat} (w : Bank n) (x : Nat) : Bank n := pack n (step (unpack w) x)

def scan (n : Nat) (d : List Nat) : Bank n := d.foldl update (pack n init)

private theorem scan_eq (n : Nat) (d : List Nat) (len : d.length ≤ n) (vol : d.sum ≤ 4*n) :
    scan n d = pack n (read d) := by
  induction d using List.reverseRecOn with
  | nil => rfl
  | append_singleton d x ih =>
    simp only [List.sum_append,List.length_append,List.length_cons,List.length_nil,
      List.sum_cons,List.sum_nil] at len vol
    have ll : d.length ≤ n := by omega
    have vv : d.sum ≤ 4*n := by omega
    rw [read_append,show scan n (d ++ [x]) = update (scan n d) x by
      simp only [scan,List.foldl_append,List.foldl_cons,List.foldl_nil]]
    rw [ih ll vv,update,unpack_pack n d ll vv]
    rfl

/-- Simulation holds at every prefix, including the empty one. -/
theorem scan_prefix {d p : List Nat} (h : p <+: d)
    (sparse : d.sum + 2*d.count 1 ≤ 4*d.length) :
    unpack (scan d.length p) = read p := by
  have sum := h.sublist.sum_le_sum (fun _ _ => Nat.zero_le _)
  have vol : p.sum ≤ 4*d.length := by omega
  rw [scan_eq _ p h.length_le vol,unpack_pack _ p h.length_le vol]

/-- Operational count, one fixed register transition per input symbol.
The count is an annotation on the execution, not a register of the machine. -/
inductive Execution (n : Nat) : List Nat → Bank n → Nat → Prop
  | start : Execution n [] (pack n init) 0
  | push {d : List Nat} {w : Bank n} {k : Nat} (x : Nat)
      (h : Execution n d w k) (fits : x < 2^bits n) :
      Execution n (d ++ [x]) (update w x) (k+1)

theorem scan_steps (n : Nat) (d : List Nat) (vol : d.sum ≤ 4*n) :
    Execution n d (scan n d) d.length := by
  induction d using List.reverseRecOn with
  | nil => exact .start
  | append_singleton d x ih =>
    simp at vol
    have bound := enough_bits n
    rw [show scan n (d ++ [x]) = update (scan n d) x by
      simp only [scan,List.foldl_append,List.foldl_cons,List.foldl_nil],
      List.length_append, List.length_singleton]
    exact .push x (ih (by omega)) (by omega)

/-- Theorem 3.1 (upper bound): the finite-state algorithm knows only the
length, executes exactly one fixed update per entry, and decides correctly.
Each update consists of register projections, comparisons, increments,
one sum, one minimum and two maxima. -/
theorem streaming_upper (d : List Nat) (pos : ∀ x ∈ d, 1 ≤ x)
    (sparse : d.sum + 2*d.count 1 ≤ 4*d.length) :
    Fintype.card (Bank d.length) = 2 ^ (10*(d.length.log2 + 3)) ∧
    Execution d.length d (scan d.length d) d.length ∧
    (accept (unpack (scan d.length d)) = true ↔ Planaric d) := by
  refine ⟨bank_size _,scan_steps _ _ (by omega),?_⟩
  rw [scan_prefix (List.prefix_refl d) sparse]
  exact correct d pos sparse

end SparseBoundary.StreamUpper

