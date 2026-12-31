import Outline

/-! Build all nonempty branches of the balanced separator tree. A home key
lists the successive regions down to the first cut containing the vertex.
The trace records exactly the induced subproblems submitted to the picker. -/
namespace Recognition.DirectTree
open Recognition.Outline

abbrev Picker := List Nat → Option (List Nat × (Nat → Nat))

def Sound (edge : Nat → Nat → Bool) (pick : Picker) : Prop :=
  ∀ {xs S : List Nat} {g : Nat → Nat}, xs.Nodup → pick xs = some (S,g) →
    S ⊆ xs ∧ S.Nodup ∧ S.length*S.length ≤ 64*xs.length ∧
    (∀ i, 2*(child xs S g i).length ≤ xs.length) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, a ∉ S → b ∉ S → edge a b = true → g a = g b)

def Complete (vs : List Nat) (pick : Picker) : Prop :=
  ∀ {xs : List Nat}, xs ⊆ vs → xs.Nodup → xs ≠ [] → ∃ S g, pick xs = some (S,g)

private theorem mem_child {xs S : List Nat} {g : Nat → Nat} {i x : Nat} :
    x ∈ child xs S g i ↔ x ∈ xs ∧ x ∉ S ∧ g x = i := by
  simp [child,List.mem_filter]

/-- Each surviving region label is visited once, even if labels are sparse. -/
private def labels (S : List Nat) (g : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := labels S g xs
    if x ∈ S ∨ g x ∈ rest then rest else g x :: rest

private theorem labels_nd (xs S : List Nat) (g : Nat → Nat) : (labels S g xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [labels]
    split
    · exact ih
    · rename_i h; exact List.nodup_cons.mpr ⟨fun m => h (Or.inr m), ih⟩

private theorem child_empty {xs S : List Nat} {g : Nat → Nat} {i : Nat}
    (absent : i ∉ labels S g xs) : child xs S g i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨mem,alive,rfl⟩ := mem_child.mp hx
  apply absent
  clear hx absent
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [labels]
    rcases List.mem_cons.mp mem with rfl|next
    · split
      · rename_i h
        exact h.resolve_left alive
      · exact List.mem_cons_self
    · have seen := ih next
      split
      · exact seen
      · exact List.mem_cons_of_mem _ seen

abbrev Home := Nat → Key
private abbrev Report := List (List Nat) × Option Home

/-- Store the child results before constructing any lookup function.
Evaluating a home key never reruns the separator search. -/
private def visit (f : Nat → Report) : List Nat → List (List Nat) × Option (Nat → Home)
  | [] => ([], some fun _ _ => [])
  | i :: is =>
    let u := f i
    let v := visit f is
    (u.1 ++ v.1, do
      let a ← u.2
      let b ← v.2
      return fun j => if j = i then a else b j)

private theorem visit_spec {f : Nat → Report} {is : List Nat} {d : Nat → Home}
    (eq : (visit f is).2 = some d) : ∀ i ∈ is, (f i).2 = some (d i) := by
  induction is generalizing d with
  | nil => simp
  | cons j js ih =>
    simp only [visit] at eq
    cases first : (f j).2 with
    | none => simp [first] at eq
    | some a =>
      cases rest : (visit f js).2 with
      | none => simp [first,rest] at eq
      | some b =>
        simp [first,rest] at eq
        subst d
        intro i hi
        by_cases e : i = j
        · simpa [e] using first
        · simpa [e] using ih rest i ((List.mem_cons.mp hi).resolve_left e)

private theorem visit_some {f : Nat → Report} {is : List Nat}
    (h : ∀ i, ∃ d, (f i).2 = some d) : ∃ d, (visit f is).2 = some d := by
  induction is with
  | nil => exact ⟨_,rfl⟩
  | cons i is ih =>
    obtain ⟨u,hu⟩ := h i
    obtain ⟨v,hv⟩ := ih
    simp [visit,hu,hv]

private theorem visit_trace (f : Nat → Report) (is : List Nat) :
    (visit f is).1 = is.flatMap (fun i => (f i).1) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [visit,ih]

private def run (pick : Picker) : Nat → List Nat → Report
  | 0, xs => ([], if xs = [] then some (fun _ => []) else none)
  | fuel+1, xs =>
    if xs = [] then ([],some fun _ => []) else
    match pick xs with
    | none => ([xs],none)
    | some (S,g) =>
      let v := visit (fun i => run pick fuel (child xs S g i)) (labels S g xs)
      (xs :: v.1, v.2.map fun d x => if x ∈ S then [] else g x :: d (g x) x)

def build (pick : Picker) (xs : List Nat) : Option Home := (run pick xs.length xs).2

def calls (pick : Picker) (xs : List Nat) : List (List Nat) := (run pick xs.length xs).1

private theorem run_some {edge pick vs} (ok : Sound edge pick) (tot : Complete vs pick)
    (fuel : Nat) (xs : List Nat) (sub : xs ⊆ vs) (nd : xs.Nodup) (le : xs.length ≤ fuel) :
    ∃ h, (run pick fuel xs).2 = some h := by
  induction fuel generalizing xs with
  | zero =>
    have emp := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
    simp [emp,run]
  | succ fuel ih =>
    by_cases emp : xs = []
    · simp [run,emp]
    obtain ⟨S,g,hit⟩ := tot sub nd emp
    have half := (ok nd hit).2.2.2.1
    let f i := run pick fuel (child xs S g i)
    have good (i) : ∃ d, (f i).2 = some d := by
      apply ih _ (fun _ h => sub (mem_child.mp h).1) (List.filter_sublist.nodup nd)
      have := half i
      have := List.length_pos_iff.mpr emp
      omega
    obtain ⟨d,eq⟩ := visit_some (is := labels S g xs) good
    dsimp [f] at eq
    simp [run, emp, hit, eq]

theorem build_some {edge pick xs} (ok : Sound edge pick) (tot : Complete xs pick)
    (nd : xs.Nodup) : ∃ h, build pick xs = some h :=
  run_some ok tot _ _ (fun _ h => h) nd (Nat.le_refl _)

private theorem unit_mass (xs : List Nat) : mass (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at *; omega

private theorem unit_weight (xs : List Nat) : weight (fun _ => 1) xs = xs.length :=
  unit_mass xs

private theorem empty_layout (edge : Nat → Nat → Bool) (h : Home) :
    ∃ D : Layout [] (fun a b => edge a b = true) (fun _ => 1), D.home = h :=
  ⟨⟨h, by simp, fun _ => ⟨[],[],by simp,by simp,rfl,.stop _,by simp⟩⟩, rfl⟩

private theorem run_spec {edge pick} (ok : Sound edge pick) (fuel : Nat)
    {xs : List Nat} {h : Home} (nd : xs.Nodup) (eq : (run pick fuel xs).2 = some h) :
    ∃ D : Layout xs (fun a b => edge a b = true) (fun _ => 1), D.home = h := by
  induction fuel generalizing xs h with
  | zero =>
    by_cases emp : xs = []
    · subst xs; exact empty_layout _ _
    · simp [emp,run] at eq
  | succ fuel ih =>
    by_cases emp : xs = []
    · subst xs; exact empty_layout _ _
    cases hit : pick xs with
    | none => simp [run,emp,hit] at eq
    | some pair =>
      obtain ⟨S,g⟩ := pair
      obtain ⟨ss,ns,budget,half,apart⟩ := ok nd hit
      let kids i := child xs S g i
      let f i := run pick fuel (kids i)
      have result : ((visit f (labels S g xs)).2.map
          fun d x => if x ∈ S then [] else g x :: d (g x) x) = some h := by
        simpa [run,emp,hit,kids,f] using eq
      obtain ⟨d,vd,rfl⟩ := Option.map_eq_some_iff.mp result
      have down (i) : ∃ D : Layout (kids i) (fun a b => edge a b = true) (fun _ => 1),
          D.home = d i := by
        by_cases occurs : i ∈ labels S g xs
        · exact ih (List.filter_sublist.nodup nd) (visit_spec vd i occurs)
        · unfold kids
          rw [child_empty occurs]
          exact empty_layout _ _
      rw [← unit_mass S, ← unit_weight xs] at budget
      have smaller (i) : 2*weight (fun _ => 1) (kids i) ≤ weight (fun _ => 1) xs := by
        simpa [unit_weight] using half i
      refine ⟨⟨fun x => if x ∈ S then [] else g x :: d (g x) x,?_,?_⟩,rfl⟩
      · intro a ha b hb e
        by_cases sa : a ∈ S
        · exact Or.inl (by simp [sa,isAncestor])
        by_cases sb : b ∈ S
        · exact Or.inr (by simp [sb,isAncestor])
        have same := apart a ha b hb sa sb e
        obtain ⟨D,hd⟩ := down (g b)
        have A : a ∈ kids (g b) := mem_child.mpr ⟨ha,sa,same⟩
        have B : b ∈ kids (g b) := mem_child.mpr ⟨hb,sb,rfl⟩
        simpa [sa,sb,same,hd,isAncestor] using D.nested a A b B e
      · intro p
        cases p with
        | nil =>
          refine ⟨S,[mass (fun _ => 1) S],ss,ns,by simp,
            .branch budget (child:=0) (by omega) (.stop _),?_⟩
          intro v _ pre
          by_cases hv : v ∈ S
          · exact hv
          · simp [hv,isAncestor] at pre
        | cons i p =>
          obtain ⟨D,hd⟩ := down i
          obtain ⟨s,cs,sub,nod,count,chain,enters⟩ := D.path p
          refine ⟨S++s,mass (fun _ => 1) S::cs,?_,?_,?_,.branch budget (smaller i) chain,?_⟩
          · intro v hv
            rcases List.mem_append.mp hv with left|right
            · exact ss left
            · exact (mem_child.mp (sub right)).1
          · exact List.nodup_append.mpr ⟨ns,nod,fun _ a _ b e => (mem_child.mp (sub b)).2.1 (e ▸ a)⟩
          · simpa [mass,List.sum_append] using congrArg (fun k => mass (fun _ => 1) S+k) count
          · intro v hv pre
            by_cases here : v ∈ S
            · exact List.mem_append_left _ here
            · have ⟨e,pp⟩ : g v=i ∧ isAncestor (d (g v) v) p := by simpa [here,isAncestor] using pre
              rw [e,←hd] at pp
              exact List.mem_append_right _ (enters v (mem_child.mpr ⟨hv,here,e⟩) pp)

theorem build_spec {edge pick xs h} (ok : Sound edge pick) (nd : xs.Nodup)
    (eq : build pick xs = some h) :
    ∃ D : Layout xs (fun a b => edge a b = true) (fun _ => 1), D.home = h :=
  run_spec ok xs.length nd eq


/-! Size of the recorded search. Region classes exclude the chosen cut,
so each nonempty cut can be charged to a distinct vertex. -/

private theorem contains_false {x : Nat} {S : List Nat} : S.contains x = false ↔ x ∉ S := by simp

private theorem add_vertex (x : Nat) (xs S : List Nat) (g : Nat → Nat) (is : List Nat)
    (nd : is.Nodup) :
    (is.flatMap (child (x::xs) S g)).length =
      (is.flatMap (child xs S g)).length + if x ∉ S ∧ g x ∈ is then 1 else 0 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [List.flatMap_cons,List.length_append,ih tail,List.mem_cons]
    have step : (child (x::xs) S g i).length =
        (child xs S g i).length + if x ∉ S ∧ g x = i then 1 else 0 := by
      simp only [child,List.filter_cons,Bool.and_eq_true,Bool.not_eq_true',
        contains_false,decide_eq_true_eq]
      split <;> simp
    rw [step]
    by_cases alive : x ∈ S
    · simp [alive]
    by_cases eq : g x = i
    · simp [alive,eq,fresh]; omega
    · simp [alive,eq,Nat.add_assoc]

private theorem packed (xs S : List Nat) (g : Nat → Nat) (is : List Nat)
    (nd : is.Nodup) :
    (is.flatMap (child xs S g)).length ≤ (xs.filter fun x => !(S.contains x)).length := by
  induction xs with
  | nil => clear nd; induction is <;> simp_all [child]
  | cons x xs ih =>
    rw [add_vertex x xs S g is nd,List.filter_cons]
    simp only [Bool.not_eq_true',contains_false]
    by_cases e : x ∈ S
    · simpa [e] using ih
    · rw [ite_eq_left e];simp only [List.length_cons];split <;> omega

private theorem visit_le (f : Nat → Report) (xs S : List Nat) (g : Nat → Nat) (n : Nat)
    (cost : ∀ i, (f i).1.length ≤ n * (child xs S g i).length) :
    (visit f (labels S g xs)).1.length ≤ n * (xs.filter fun x => !(S.contains x)).length := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left n (packed xs S g _ (labels_nd xs S g)))
  rw [visit_trace]
  generalize labels S g xs = is
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons,List.length_append,Nat.mul_add]
    exact Nat.add_le_add (cost i) ih

private theorem run_sub {pick : Picker} {fuel : Nat} {xs ys : List Nat}
    (h : ys ∈ (run pick fuel xs).1) :
    ys.Sublist xs ∧ ys ≠ [] := by
  induction fuel generalizing xs with
  | zero => simp [run] at h
  | succ n ih =>
    by_cases emp : xs = []
    · simp [run,emp] at h
    cases hit : pick xs with
    | none =>
      have eq : ys = xs := by simpa [run,emp,hit] using h
      subst ys
      exact ⟨.refl _,emp⟩
    | some u =>
      obtain ⟨S,g⟩ := u
      simp only [run,emp,↓reduceIte,hit,visit_trace,List.mem_cons,List.mem_flatMap] at h
      rcases h with rfl|⟨_,_,h⟩
      · exact ⟨.refl _,emp⟩
      · obtain ⟨sub,ne⟩ := ih h
        exact ⟨sub.trans List.filter_sublist,ne⟩

theorem calls_sublist {pick : Picker} {xs ys : List Nat} (h : ys ∈ calls pick xs) :
    ys.Sublist xs ∧ ys ≠ [] := run_sub h

theorem calls_size {pick : Picker} {xs ys : List Nat} (h : ys ∈ calls pick xs) :
    ys.length ≤ xs.length := (calls_sublist h).1.length_le

private theorem run_length (pick : Picker) (fuel : Nat) (xs : List Nat) :
    (run pick fuel xs).1.length ≤ fuel * xs.length := by
  induction fuel generalizing xs with
  | zero => simp [run]
  | succ n ih =>
    by_cases emp : xs = []
    · simp [run,emp]
    have pos := List.length_pos_iff.mpr emp
    cases hit : pick xs with
    | none => simp [run,emp,hit,Nat.succ_mul];omega
    | some u =>
      obtain ⟨S,g⟩ := u
      have cost := visit_le (fun i => run pick n (child xs S g i)) xs S g n (fun i => ih _)
      have le := Nat.le_trans cost (Nat.mul_le_mul_left _ (List.length_filter_le _ _))
      simp only [run,emp,↓reduceIte,hit,List.length_cons,Nat.succ_mul]
      omega

theorem calls_length (pick : Picker) (xs : List Nat) :
    (calls pick xs).length ≤ xs.length * xs.length := run_length pick _ _

private theorem run_linear {edge pick} (ok : Sound edge pick)
    (nonempty : ∀ {xs S g}, pick xs = some (S,g) → S ≠ [])
    (fuel : Nat) (xs : List Nat) (nd : xs.Nodup) :
    (run pick fuel xs).1.length ≤ xs.length := by
  induction fuel generalizing xs with
  | zero => simp [run]
  | succ n ih =>
    by_cases emp : xs = []
    · simp [run,emp]
    have pos := List.length_pos_iff.mpr emp
    cases hit : pick xs with
    | none => simp [run,emp,hit];omega
    | some u =>
      obtain ⟨S,g⟩ := u
      have cost := visit_le (fun i => run pick n (child xs S g i)) xs S g 1
        (fun i => by rw [Nat.one_mul];exact ih _ (List.filter_sublist.nodup nd))
      have strict : (xs.filter fun x => !(S.contains x)).length < xs.length := by
        apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
        intro eq
        have all := List.length_filter_eq_length_iff.mp eq
        have inside := (ok nd hit).1
        have ne := nonempty hit
        cases S with
        | nil => contradiction
        | cons x t => simpa using all x (inside List.mem_cons_self)
      rw [Nat.one_mul] at cost
      simp only [run,emp,↓reduceIte,hit,List.length_cons]
      omega

theorem calls_linear {edge pick xs} (ok : Sound edge pick)
    (nonempty : ∀ {xs S g}, pick xs = some (S,g) → S ≠ []) (nd : xs.Nodup) :
    (calls pick xs).length ≤ xs.length := run_linear ok nonempty _ _ nd

end Recognition.DirectTree
