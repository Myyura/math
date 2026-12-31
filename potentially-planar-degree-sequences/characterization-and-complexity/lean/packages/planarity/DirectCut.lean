import Outline

/-! Direct separator search on a decoded graph. Only short sublists are
generated. A single pass merging the endpoint classes of uncut edges
produces a region labelling finer than any admissible partition. -/
namespace Recognition.DirectCut
open Recognition.Outline

private def short : List Nat → Nat → List (List Nat)
  | [], _ => [[]]
  | _::_, 0 => [[]]
  | x::xs, k+1 => short xs (k+1) ++ (short xs k).map (x :: ·)

def candidates (xs : List Nat) := short xs (64*xs.length).sqrt

private theorem member {S xs : List Nat} (sub : S.Sublist xs)
    {k : Nat} (bound : S.length ≤ k) : S ∈ short xs k := by
  induction sub generalizing k with
  | slnil => simp [short]
  | @cons a b x _ ih =>
    cases k with
    | zero =>
      have e := List.eq_nil_of_length_eq_zero (show a.length=0 by omega)
      simp [e,short]
    | succ k => exact List.mem_append_left _ (ih bound)
  | @cons_cons a b x _ ih =>
    cases k with
    | zero => simp at bound
    | succ k =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨a,ih (by simpa using bound),rfl⟩)

private theorem count_short (xs : List Nat) (k : Nat) :
    (short xs k).length ≤ (xs.length+1)^k ∧ (short xs k).length ≤ 2^xs.length := by
  induction xs generalizing k with
  | nil => simp [short]
  | cons x xs ih =>
    cases k with
    | zero => simp [short, Nat.one_le_two_pow]
    | succ k =>
      simp only [short,List.length_cons,List.length_append,List.length_map]
      constructor
      · have grow := Nat.pow_le_pow_left (Nat.le_succ (xs.length+1)) k
        apply Nat.le_trans (Nat.add_le_add (ih (k+1)).1 (ih k).1)
        rw [Nat.pow_succ, Nat.pow_succ (xs.length+1+1) k]
        rw [←Nat.mul_succ]
        exact Nat.mul_le_mul_right _ grow
      · apply Nat.le_trans (Nat.add_le_add (ih (k+1)).2 (ih k).2)
        rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.le_refl _

theorem count (xs : List Nat) : (candidates xs).length ≤ (xs.length+1)^((64*xs.length).sqrt) :=
  (count_short xs _).1

theorem count_exp (xs : List Nat) : (candidates xs).length ≤ 2^xs.length :=
  (count_short xs _).2

def arcs (edge : Nat → Nat → Bool) (xs S : List Nat) :=
  (xs.flatMap fun a => xs.map (a, ·)).filter fun (a,b) =>
    !(S.contains a) && !(S.contains b) && edge a b

theorem arc_count (edge : Nat → Nat → Bool) (xs S : List Nat) :
    (arcs edge xs S).length ≤ xs.length*xs.length := by
  have size (ys : List Nat) :
      (ys.flatMap fun a => xs.map (a, ·)).length = ys.length*xs.length := by
    induction ys with
    | nil => simp
    | cons _ _ ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (size xs))

private theorem arc_mem {edge : Nat → Nat → Bool} {xs S : List Nat} {a b : Nat} :
    (a,b) ∈ arcs edge xs S ↔ a ∈ xs ∧ b ∈ xs ∧ a ∉ S ∧ b ∉ S ∧ edge a b = true := by
  simp [arcs, and_assoc]

/-- A table of relabellings, newest first. Each entry stores both
endpoint labels *before* the corresponding merge. Looking up a label
visits each entry exactly once. -/
private def lookup : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | e::es, x => let i := lookup es x; if i = e.2 then e.1 else i

def table : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | e::es =>
    let t := table es
    (lookup t e.1, lookup t e.2) :: t

theorem table_size (es : List (Nat × Nat)) : (table es).length = es.length := by
  induction es <;> simp_all [table]

private def labels (es : List (Nat × Nat)) := lookup (table es)

private theorem merge (e : Nat × Nat) (es : List (Nat × Nat)) (x : Nat) :
    labels (e::es) x =
      if labels es x = labels es e.2 then labels es e.1 else labels es x := by
  simp only [labels,table,lookup]
  rfl

private theorem joins {es : List (Nat × Nat)} {a b : Nat} (h : (a,b) ∈ es) :
    labels es a = labels es b := by
  induction es with
  | nil => simp at h
  | cons e es ih =>
    rcases List.mem_cons.mp h with rfl | m
    · simp [merge]
    · simp only [merge, ih m]

private theorem refine_labels {es : List (Nat × Nat)} {f : Nat → Nat}
    (agree : ∀ a b, (a,b) ∈ es → f a = f b) {x y : Nat} (h : labels es x = labels es y) :
    f x = f y := by
  induction es generalizing x y with
  | nil => change x=y at h; rw [h]
  | cons e es ih =>
    have old := @ih (fun a b ab => agree a b (List.mem_cons_of_mem _ ab))
    have pair := agree e.1 e.2 (List.mem_cons_self ..)
    rw [merge,merge] at h
    split at h <;> split at h
    · exact old (by exact ‹labels es x = _›.trans ‹labels es y = _›.symm)
    · exact ((old ‹labels es x = _›).trans pair.symm).trans (old h)
    · exact ((old h).trans pair).trans (old ‹labels es y = _›.symm)
    · exact old h

def regions (edge : Nat → Nat → Bool) (xs S : List Nat) := labels (arcs edge xs S)

private def test (edge : Nat → Nat → Bool) (xs S : List Nat) :=
  let g := regions edge xs S
  decide (S ≠ [] ∧ S.Nodup ∧ S ⊆ xs ∧ S.length*S.length ≤ 64*xs.length) &&
    xs.all (fun v => decide (2*(child xs S g (g v)).length ≤ xs.length))

def find (edge : Nat → Nat → Bool) (xs : List Nat) : Option (List Nat × (Nat → Nat)) :=
  ((candidates xs).find? (test edge xs)).map fun S => (S, regions edge xs S)


private theorem child_mem {xs S : List Nat} {f : Nat → Nat} {v i : Nat} :
    v ∈ child xs S f i ↔ v ∈ xs ∧ v ∉ S ∧ f v = i := by
  simp [child]

private theorem found {edge : Nat → Nat → Bool} {xs S : List Nat} {g : Nat → Nat}
    (h : find edge xs = some (S,g)) :
    S ≠ [] ∧ S.Nodup ∧ S ⊆ xs ∧ S.length*S.length ≤ 64*xs.length ∧
    (∀ v ∈ xs, 2*(child xs S g (g v)).length ≤ xs.length) ∧ g = regions edge xs S := by
  obtain ⟨T,ok,eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have pass := List.find?_some ok
  simpa [test,List.all_eq_true,and_assoc] using pass

theorem find_nonempty {edge : Nat → Nat → Bool} {xs S : List Nat} {g : Nat → Nat}
    (h : find edge xs = some (S,g)) : S ≠ [] := (found h).1

theorem find_spec {edge : Nat → Nat → Bool} {xs S : List Nat} {g : Nat → Nat}
    (h : find edge xs = some (S,g)) :
    S ⊆ xs ∧ S.Nodup ∧ S.length*S.length ≤ 64*xs.length ∧
    (∀ i, 2*(child xs S g i).length ≤ xs.length) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, a ∉ S → b ∉ S → edge a b = true → g a = g b) := by
  obtain ⟨_,nd,sub,budget,half,rfl⟩ := found h
  refine ⟨sub,nd,budget,?_,?_⟩
  · intro i
    cases q : child xs S (regions edge xs S) i with
    | nil => simp
    | cons a t =>
      have h := child_mem.mp (show a ∈ child xs S (regions edge xs S) i by simp [q])
      have good := half a h.1
      rw [h.2.2,q] at good
      exact good
  · intro a ax b bx ac bc ab
    exact joins (arc_mem.mpr ⟨ax,bx,ac,bc,ab⟩)

private theorem unit_mass (xs : List Nat) : mass (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [mass] at *;omega

private theorem unit_weight (xs : List Nat) : weight (fun _ => 1) xs = xs.length :=
  unit_mass xs

private theorem enlarge {xs C : List Nat} (sub : C ⊆ xs)
    (nd : xs.Nodup) (ne : xs ≠ []) (small : C.length*C.length ≤ 64*xs.length) :
    ∃ S : List Nat, S ∈ candidates xs ∧ S.Nodup ∧ S ≠ [] ∧ C ⊆ S ∧ S ⊆ xs ∧
      S.length*S.length ≤ 64*xs.length := by
  have aux {S : List Nat} (ss : S.Sublist xs) (bud : S.length*S.length ≤ 64*xs.length) :
      S ∈ candidates xs := by
    apply member ss
    apply Nat.le_of_not_lt
    intro bad
    have large := Nat.mul_le_mul bad bad
    have ls := Nat.lt_succ_sqrt (64*xs.length)
    omega
  by_cases emp : C = []
  · subst C
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have sl : [x].Sublist (x::xs) := List.Sublist.cons_cons _ (List.nil_sublist _)
      have sz : [x].length*[x].length ≤ 64*(x::xs).length := by simp;omega
      exact ⟨[x],aux sl sz,by simp,by simp,by simp,sl.subset,sz⟩
  · let S := xs.filter (fun x => C.contains x)
    have sl : S.Sublist xs := List.filter_sublist
    have ss : S ⊆ C := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
    have cs : C ⊆ S := fun _ h => List.mem_filter.mpr ⟨sub h,List.contains_iff_mem.mpr h⟩
    have sn := sl.nodup nd
    have l := sn.length_le_of_subset ss
    have sz := Nat.le_trans (Nat.mul_le_mul l l) small
    have pos : S ≠ [] := by
      have : 0 < S.length := by
        cases h : C with
        | nil => contradiction
        | cons x _ =>
          have hx : x ∈ S := cs (by simp [h])
          exact List.length_pos_of_mem hx
      intro h; simp [h] at this
    exact ⟨S,aux sl sz,sn,pos,cs,sl.subset,sz⟩

theorem find_some {edge : Nat → Nat → Bool} {vs xs : List Nat}
    (sep : Separators vs (fun a b => edge a b = true) (fun _ => 1))
    (sub : xs ⊆ vs) (nd : xs.Nodup) (ne : xs ≠ []) :
    ∃ S g, find edge xs = some (S,g) := by
  obtain ⟨C,f,subC,_,budget,half,uncut⟩ := sep xs sub nd ne
  rw [unit_mass,unit_weight] at budget
  obtain ⟨S,mem,ns,non,cs,sx,sz⟩ := enlarge subC nd ne budget
  have finer : ∀ a b, (a,b) ∈ arcs edge xs S → f a = f b := by
    intro a b h
    obtain ⟨ax,bx,ac,bc,ab⟩ := arc_mem.mp h
    exact uncut a ax b bx (fun h => ac (cs h)) (fun h => bc (cs h)) ab
  have pass : test edge xs S = true := by
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨non,ns,sx,sz⟩,List.all_eq_true.mpr ?_⟩
    intro v _
    apply decide_eq_true
    let g := regions edge xs S
    have small : child xs S g (g v) ⊆ child xs C f (f v) := by
      intro u hu
      obtain ⟨ux,uc,eq⟩ := child_mem.mp hu
      exact child_mem.mpr ⟨ux,fun h => uc (cs h),refine_labels finer eq⟩
    have ndup : (child xs S g (g v)).Nodup := List.filter_sublist.nodup nd
    have h := half (f v)
    rw [unit_weight,unit_weight] at h
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ndup.length_le_of_subset small)) h
  cases eq : (candidates xs).find? (test edge xs) with
  | none => exact False.elim (List.find?_eq_none.mp eq S mem pass)
  | some T => exact ⟨T,regions edge xs T,by simp [find,eq]⟩

end Recognition.DirectCut
