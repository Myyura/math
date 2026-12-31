import RevisionFrame

/-! The paths and their four matchings. A position between successive
blocks is represented by the number of complete blocks to its left.
This allows the two ends of a strip to use the same indexing convention. -/
namespace Recognition.RevisionConstruction.Plan
open Reduction RevisionBase SourceMap
variable {I : Instance} (P : Plan I)

noncomputable def tile (u : P.UnitPos) := [P.x 1 u,P.x 2 u,P.x 3 u,P.x 0 u]

noncomputable def strip (i : Place I) : ∀ n, n ≤ P.weight i → List Nat
  | 0, _ => []
  | n+1, h => strip i n (by omega) ++ P.tile ⟨i,n,h⟩

noncomputable def tail (i : Place I) :=
  P.strip i (P.weight i) le_rfl ++ [cap i]

theorem mem_tile {v : Nat} {u : P.UnitPos} :
    v ∈ P.tile u ↔ ∃ t, P.x t u = v := by
  simp only [tile,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨0,rfl⟩
  · rintro ⟨t,rfl⟩
    fin_cases t <;> simp

theorem strip_len (i : Place I) (n) (hn : n ≤ P.weight i) :
    (P.strip i n hn).length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [strip,ih,tile]; omega

theorem tail_len (i : Place I) : (P.tail i).length = 4*P.weight i + 1 := by
  simp [tail,P.strip_len]

theorem mem_strip (i : Place I) (n) (hn : n ≤ P.weight i) (v : Nat) :
    v ∈ P.strip i n hn ↔ ∃ j : Fin (P.weight i), j.val < n ∧ ∃ t, P.x t ⟨i,j⟩ = v := by
  induction n with
  | zero => simp [strip]
  | succ n ih =>
    rw [strip,List.mem_append,ih, P.mem_tile]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨⟨n,hn⟩,by simp,h⟩
    · rintro ⟨j,hj,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|he
      · exact .inl ⟨j,lt,h⟩
      · have : j = ⟨n,hn⟩ := Fin.ext he
        subst j; exact .inr h

theorem mem_tail (i : Place I) (v : Nat) :
    v ∈ P.tail i ↔ (∃ j t, P.x t ⟨i,j⟩ = v) ∨ cap i = v := by
  simp [tail,P.mem_strip,eq_comm (a := cap i)]

theorem tail_bounds {i v} (h : v ∈ P.tail i) : startX0 I ≤ v ∧ v < startI I := by
  have := positions (I := I)
  rcases (P.mem_tail i v).mp h with ⟨j,t,rfl⟩|rfl
  · have := P.x_bounds t ⟨i,j⟩; omega
  · have := cap_bounds i; omega

theorem x_cap_ne (t : Fin 4) (u : P.UnitPos) (i : Place I) : P.x t u ≠ cap i := by
  have := P.x_bounds t u
  have := cap_bounds i
  omega

theorem tail_disjoint (i j : Place I) (ne : i ≠ j) (v) (hv : v ∈ P.tail i) : v ∉ P.tail j := by
  intro hv'
  rcases (P.mem_tail _ _).mp hv with ⟨l,t,rfl⟩|rfl <;>
    rcases (P.mem_tail _ _).mp hv' with ⟨k,u,e⟩|e
  · exact ne (congrArg Sigma.fst (P.x_inj e).2.symm)
  · exact P.x_cap_ne _ _ _ e.symm
  · exact P.x_cap_ne _ _ _ e
  · exact ne (cap_inj e.symm)

theorem nodup_strip (i : Place I) (n) (hn : n ≤ P.weight i) : (P.strip i n hn).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [strip,List.nodup_append]
    refine ⟨ih _,?_,?_⟩
    · have he (t u : Fin 4) (j) : P.x t j = P.x u j ↔ t = u :=
        ⟨fun e => (P.x_inj e).1,fun e => e ▸ rfl⟩
      simp [tile,he]
    · intro v hv w hw' he; subst w
      obtain ⟨j,hj,t,rfl⟩ := (P.mem_strip _ _ _ _).mp hv
      obtain ⟨u,e⟩ := P.mem_tile.mp hw'
      have eq : (⟨n,hn⟩ : Fin (P.weight i)) = j := by simpa using (P.x_inj e).2
      subst j; simp at hj

theorem nodup_tail (i : Place I) : (P.tail i).Nodup := by
  rw [tail,List.nodup_append]
  refine ⟨P.nodup_strip _ _ _,by simp,?_⟩
  intro v hv w h he; subst w
  obtain ⟨j,_,t,rfl⟩ := (P.mem_strip _ _ _ _).mp hv
  exact P.x_cap_ne _ _ _ (List.mem_singleton.mp h)

theorem tail_range (v : Nat) : (∃ i, v ∈ P.tail i) ↔ startX0 I ≤ v ∧ v < startI I := by
  constructor
  · rintro ⟨i,hi⟩; exact P.tail_bounds hi
  intro hv
  have hx (t : Fin 4) (h : offset I t ≤ v ∧ v < offset I t + mass I) :
      ∃ i, v ∈ P.tail i := by
    obtain ⟨⟨i,j⟩,e⟩ := (P.x_range t v).mpr h
    exact ⟨i,(P.mem_tail _ _).mpr (.inl ⟨j,t,e⟩)⟩
  by_cases h : v < startX1 I
  · exact hx 0 ⟨hv.1,h⟩
  by_cases g : v < startY I
  · exact hx 1 ⟨Nat.le_of_not_lt h,g⟩
  by_cases c : v < startX2 I
  · obtain ⟨i,e⟩ := (cap_range I v).mpr ⟨Nat.le_of_not_lt g,c⟩
    exact ⟨i,(P.mem_tail _ _).mpr (.inr e)⟩
  by_cases b : v < startX3 I
  · exact hx 2 ⟨Nat.le_of_not_lt c,b⟩
  · exact hx 3 ⟨Nat.le_of_not_lt b,hv.2⟩

abbrev Cut := Σ i : Place I, Fin (P.weight i + 1)

noncomputable def src (k : P.Cut) : Nat :=
  if h : k.2.val = 0 then P.a k.1 else P.x 0 ⟨k.1,k.2.val-1,by omega⟩

noncomputable def dst (k : P.Cut) : Nat :=
  if h : k.2.val < P.weight k.1 then P.x 1 ⟨k.1,k.2.val,h⟩ else cap k.1

private theorem split_strip (i : Place I) (j : Fin (P.weight i)) (n) (hn : n ≤ P.weight i)
    (hj : j.val < n) : ∃ l, P.strip i n hn =
      P.strip i j.val (Nat.le_of_lt j.isLt) ++ P.tile ⟨i,j⟩ ++ l := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [strip]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|he
    · obtain ⟨l,hl⟩ := ih (by omega) lt
      rw [hl]; exact ⟨_, List.append_assoc ..⟩
    · subst n; exact ⟨[],by simp⟩

private theorem prior (i : Place I) (j : Fin (P.weight i + 1)) :
    ∃ l, P.a i :: P.strip i j.val (by omega) = l ++ [P.src ⟨i,j⟩] := by
  rcases j with ⟨_|n,h⟩
  · exact ⟨[],rfl⟩
  · refine ⟨P.a i :: (P.strip i n (by omega) ++ [P.x 1 ⟨i,n,by omega⟩,
      P.x 2 ⟨i,n,by omega⟩,P.x 3 ⟨i,n,by omega⟩]),?_⟩
    simp [src,strip,tile]

private theorem before (l : List Nat) {x y : Nat} {r : List Nat}
    (h : Consecutive x y r) : Consecutive x y (l ++ r) := by
  induction l with
  | nil => exact h
  | cons z _ ih => exact .later ih z

theorem internal (u : P.UnitPos) :
    let ys := P.a u.1 :: P.tail u.1
    Consecutive (P.x 1 u) (P.x 2 u) ys ∧ Consecutive (P.x 2 u) (P.x 3 u) ys ∧
    Consecutive (P.x 3 u) (P.x 0 u) ys := by
  rcases u with ⟨i,j⟩
  obtain ⟨l,e⟩ := P.split_strip i j _ le_rfl j.isLt
  simp only [tail,e,List.append_assoc]
  exact ⟨.later (before _ (.here _)) _,.later (before _ (.later (.here _) _)) _,
    .later (before _ (.later (.later (.here _) _) _)) _⟩

theorem join (k : P.Cut) : Consecutive (P.src k) (P.dst k) (P.a k.1 :: P.tail k.1) := by
  rcases k with ⟨i,j⟩
  obtain ⟨l,h⟩ := P.prior i j
  change Consecutive _ _ (P.a i :: (P.strip i _ le_rfl ++ _))
  by_cases hj : j.val < P.weight i
  · obtain ⟨r,e⟩ := P.split_strip i ⟨j.val,hj⟩ _ le_rfl hj
    simp only [e,List.append_assoc,← List.cons_append,h,dst,hj, dite_true]
    exact before _ (.here _)
  · have eq : P.weight i = j.val := by omega
    have e : P.strip i _ le_rfl = P.strip i j.val (by omega) := by congr
    simp only [e,← List.cons_append,h,dst,hj, dite_false]
    rw [List.append_assoc]
    exact before _ (.here _)

end Recognition.RevisionConstruction.Plan
