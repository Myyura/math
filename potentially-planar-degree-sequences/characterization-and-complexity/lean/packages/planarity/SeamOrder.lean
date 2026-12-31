import SeparatorInput

/-!
A prescribed cut in a short order of faces.

Keep the relative order within each of the two sets of faces. Outside
their shared vertices, every active vertex in the new prefix has exactly
the old sequence of incident events. Charge the shared vertices at their
full host degrees. Both the ordinary and the prescribed cuts are measured
by the actual boundary encoding used for the search.
-/

namespace Recognition.SeamOrder
open PlanarDegrees.Frontier PlanarDegrees.FrontierStep PlanarDegrees.Topology
open Overlay OverlayCoverage

/-- A vertex off the seam is incident with faces of at most one side. -/
def Separates (fs : List Face) (p : Face → Bool) (S : Finset Nat) : Prop :=
  ∀ x, x ∉ S → ∃ b, ∀ F ∈ fs, x ∈ corners F → p F = b

private def events (x : Nat) (fs : List Face) :=
  (fs.flatMap Face.sides).filter fun a => touches a.edge x

private theorem occ {x : Nat} {e : Edge} (t : touches e x) (es : List Event) :
    occurrences (es.filter (fun a => touches a.edge x)) e = occurrences es e := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    by_cases h : a.edge = e
    · simp [occurrences] at ih
      simp [occurrences,h,t,ih]
    · by_cases k : touches a.edge x <;> simp [occurrences] at ih <;>
        simp [occurrences,h,k,ih]

private theorem red (x : Nat) (es : List Event) :
    simpleDegree (reds (es.filter (fun a => touches a.edge x))) x =
      simpleDegree (reds es) x := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    by_cases k : touches a.edge x
    · simp only [List.filter_cons,k,↓reduceIte,reds,occ k]
      split
      · simpa [simpleDegree,k] using ih
      · exact ih
    · simp only [List.filter_cons,k,Bool.false_eq_true,↓reduceIte,ih,reds]
      split
      · simp [simpleDegree,k]
      · rfl

private theorem parts (p : Face → Bool) (x : Nat) (fs : List Face) (b : Bool)
    (h : ∀ F ∈ fs, x ∈ corners F → p F = b) :
    events x (fs.filter p) = if b then events x fs else [] := by
  induction fs with
  | nil => simp [events]
  | cons F fs ih =>
    specialize ih (fun G hg => h G (List.mem_cons_of_mem _ hg))
    have add (ys) : events x (F :: ys) = (F.sides.filter fun a => touches a.edge x) ++ events x ys := by simp [events]
    by_cases m : x ∈ corners F
    · cases b <;> simp [h F (by simp) m,add,ih]
    · have z : (F.sides.filter fun a => touches a.edge x) = [] := by
        simp only [List.filter_eq_nil_iff]
        intro a ha
        simp only [Face.sides,List.mem_cons,List.not_mem_nil,or_false] at ha
        simp [corners] at m
        rcases ha with rfl|rfl|rfl <;> simp [touches,m]
      cases b <;> cases k : p F <;> simp [k,add,z,ih]

private theorem split_filter {α : Type} (p : α → Bool) {xs a b : List α}
    (h : xs.filter p = a ++ b) :
    ∃ u v, xs = u ++ v ∧ u.filter p = a ∧ v.filter p = b := by
  induction xs generalizing a with
  | nil => simp at h; simp [h]
  | cons f xs ih =>
    cases a with
    | nil => exact ⟨[],_,rfl,rfl,h⟩
    | cons g a =>
      cases t : p f with
      | true =>
        simp [t] at h
        obtain ⟨u,v,rfl,hu,hv⟩ := ih h.2
        exact ⟨f::u,v,rfl,by rw [List.filter_cons_of_pos t,hu,h.1],hv⟩
      | false =>
        simp only [List.filter_cons,t,Bool.false_eq_true,↓reduceIte] at h
        obtain ⟨u,v,rfl,hu,hv⟩ := ih h
        exact ⟨f::u,v,rfl,by simpa [t] using hu,hv⟩

private theorem carry (fs : List Face) (p : Face → Bool) (S : Finset Nat)
    (sep : Separates fs p S) (read todo : List Face)
    (h : fs.filter p ++ fs.filter (fun F => !p F) = read ++ todo) :
    ∃ u v, fs = u ++ v ∧ ∀ x, x ∉ S →
      events x read = events x u ∨ events x read = [] ∨ events x todo = [] := by
  let q := fun F => !p F
  rcases List.append_eq_append_iff.mp h with ⟨t,h₁,h₂⟩|⟨t,h₁,h₂⟩
  · obtain ⟨u,v,eq,a,b⟩ := split_filter q h₂
    refine ⟨u,v,eq,?_⟩
    intro x hx
    obtain ⟨bit,k⟩ := sep x hx
    have hu := parts q x u (!bit) (fun F hf m =>
      congrArg Bool.not (k F (eq ▸ List.mem_append_left v hf) m))
    have hv := parts q x v (!bit) (fun F hf m =>
      congrArg Bool.not (k F (eq ▸ List.mem_append_right u hf) m))
    have both : events x read = events x (fs.filter p) ++ events x (u.filter q) := by
      rw [h₁,a]; simp [events]
    rw [both,parts _ _ _ _ k,hu,← b,hv]
    cases bit <;> simp
  · obtain ⟨u,v,eq,a,_⟩ := split_filter p h₁
    refine ⟨u,v,eq,?_⟩
    intro x hx
    obtain ⟨bit,k⟩ := sep x hx
    rw [← a,parts p x u bit (fun F hf => k F (eq ▸ List.mem_append_left v hf))]
    cases bit <;> simp

variable {v f : Nat}

private theorem caps (C : ClosedTrace v f) {read todo : List Face}
    (perm : (read ++ todo).Perm (List.ofFn C.faces)) (e : Edge) :
    let m := occurrences (read.flatMap Face.sides) e + occurrences (todo.flatMap Face.sides) e
    m = 0 ∨ m = 2 := by
  have h := ((perm.flatMap_right Face.sides).map Event.edge).count e
  have eq : occurrences (read.flatMap Face.sides) e + occurrences (todo.flatMap Face.sides) e =
      occurrences (sideTrace C.faces) e := by
    simpa only [occurrences,List.flatMap_append,List.map_append,List.count_append,List.ofFn_eq_map,
      List.flatMap_map,sideTrace] using h
  dsimp only
  rw [eq]
  exact paired_iff_closed.mpr ⟨_,C.accepted,C.closed⟩ e

private theorem run (C : ClosedTrace v f) {read todo : List Face}
    (perm : (read ++ todo).Perm (List.ofFn C.faces)) :
    ∃ s, replay (read.flatMap Face.sides) = some s :=
  (replay_succeeds_iff _).mpr (fun e => by have := caps C perm e;omega)

private def names (s : Inventory) := (activeNames s).eraseDups.toFinset

private theorem mem_names (s : Inventory) (x : Nat) :
    x ∈ names s ↔ ∃ e ∈ s.pending, touches e x := by
  simp [names,activeNames,List.mem_flatMap,touches]

private theorem both (C : ClosedTrace v f) {read todo : List Face} {s : Inventory}
    (perm : (read ++ todo).Perm (List.ofFn C.faces))
    (ok : replay (read.flatMap Face.sides) = some s) {x : Nat} (hx : x ∈ names s) :
    events x read ≠ [] ∧ events x todo ≠ [] := by
  obtain ⟨e,he,t⟩ := (mem_names s x).mp hx
  have a := ((replay_accurate ok).pending _).mp he
  have b := caps C perm e
  have left : occurrences (events x read) e = 1 := (occ t _).trans a
  have right : occurrences (events x todo) e = 1 := (occ t _).trans (by omega)
  constructor
  · intro h; simp [h,occurrences] at left
  · intro h; simp [h,occurrences] at right

private theorem transfer {read u : List Face} {s t : Inventory}
    (ok : replay (read.flatMap Face.sides) = some s)
    (ok' : replay (u.flatMap Face.sides) = some t)
    {x : Nat} (hx : x ∈ names s) (eq : events x read = events x u) :
    x ∈ names t ∧ s.redDegree x = t.redDegree x := by
  unfold events at eq
  constructor
  · obtain ⟨e,he,j⟩ := (mem_names s x).mp hx
    refine (mem_names _ _).mpr ⟨e,((replay_accurate ok').pending _).mpr ?_,j⟩
    rw [← occ j,← eq,occ j]
    exact ((replay_accurate ok).pending _).mp he
  · rw [(replay_accurate ok).redDegree,(replay_accurate ok').redDegree,
      ←red x,eq,red]

private theorem mono {a b : Nat} (h : a ≤ b) : cost a ≤ cost b := by
  have ha := (Nat.le_log2 (n := a+1) (by omega)).mp (Nat.le_refl _)
  have hb := (Nat.le_log2 (n := b+1) (by omega)).mpr (Nat.le_trans ha (by omega))
  unfold cost
  omega

private theorem dominate (C : ClosedTrace v f) {read todo : List Face} {s : Inventory}
    (perm : (read ++ todo).Perm (List.ofFn C.faces))
    (ok : replay (read.flatMap Face.sides) = some s) (x : Nat) :
    cost (s.redDegree x) ≤ cost (simpleDegree C.ledger.sealed x) := by
  apply mono
  rw [(replay_accurate ok).redDegree]
  simp only [simpleDegree,List.countP_eq_length_filter]
  apply (List.filter_sublist.nodup (reds_nodup _)).length_le_of_subset
  intro e he
  obtain ⟨r,j⟩ := List.mem_filter.mp he
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp (reds_seen r))
  obtain ⟨F,m,u⟩ := List.mem_flatMap.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (perm.mem_iff.mp (List.mem_append_left todo m))
  exact List.mem_filter.mpr ⟨ShortBoundary.seen C i u,j⟩

/-- The charge depends on the shared vertices in the completed host. -/
def fee (C : ClosedTrace v f) (S : Finset Nat) :=
  ∑ x ∈ S, cost (simpleDegree C.ledger.sealed x)

private theorem total (s : Inventory) :
    activeCost s = ∑ x ∈ names s, cost (s.redDegree x) :=
  (List.sum_toFinset _ (distinct_names _)).symm

private theorem total_le (C : ClosedTrace v f) {read todo : List Face} {s : Inventory}
    (perm : (read ++ todo).Perm (List.ofFn C.faces))
    (ok : replay (read.flatMap Face.sides) = some s)
    (S : Finset Nat) (t : Inventory)
    (agree : ∀ x ∈ names s, x ∉ S → x ∈ names t ∧ s.redDegree x = t.redDegree x) :
    activeCost s ≤ activeCost t + fee C S := by
  rw [total,total,← Finset.sum_inter_add_sum_sdiff (names s) S,add_comm (∑ x ∈ names s ∩ S, _)]
  apply Nat.add_le_add
  · have sub : names s \ S ⊆ names t := by
      intro x hx
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hx
      exact (agree _ a b).1
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hx
    exact (congrArg cost (agree _ a b).2).le
  · unfold fee
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right (s₁ := names s))
      (fun _ _ _ => Nat.zero_le _))
    exact Finset.sum_le_sum (fun x _ => dominate C perm ok x)

private theorem size_code (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    {read todo : List Face} {s : Inventory}
    (perm : (read ++ todo).Perm (List.ofFn C.faces))
    (ok : replay (read.flatMap Face.sides) = some s) :
    ∃ bs, Covered read s bs ∧ bs.length ≤ 1220 * activeCost s + 1 := by
  have b : ∀ xs : List Nat, xs.length ≤ (xs.map (fun x => cost (s.redDegree x))).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      unfold cost at *
      omega
  have h : (activeNames s).eraseDups.length ≤ activeCost s := b _
  obtain ⟨bs,cov,len⟩ := prefix_code C terminal read todo perm s ok
  exact ⟨bs,cov,by omega⟩

/-- Replay succeeds and the same marked boundary decoder as in §4.3
covers this prefix using the stated budget for its degree counters. -/
def Short (read : List Face) (k : Nat) : Prop :=
  ∃ s, replay (read.flatMap Face.sides) = some s ∧ activeCost s ≤ k ∧
    ∃ bs, Covered read s bs ∧ bs.length ≤ 1220*k + 1

/-- At the prescribed cut itself there is no contribution from any
vertex outside the seam. No separator theorem is needed here. -/
theorem at_cut (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    (fs : List Face) (perm : fs.Perm (List.ofFn C.faces))
    (p : Face → Bool) (S : Finset Nat) (sep : Separates fs p S) :
    Short (fs.filter p) (fee C S) := by
  let q := fun F => !p F
  have full := (List.filter_append_perm p fs).trans perm
  obtain ⟨s,ok⟩ := run C full
  have sub : names s ⊆ S := by
    intro x hx
    by_contra n
    obtain ⟨bit,h⟩ := sep x n
    obtain ⟨left,right⟩ := both C full ok hx
    cases bit with
    | false => exact left (parts p x fs false h)
    | true => exact right (parts q x fs false (fun F hf m => by simp [q,h F hf m]))
  have limit : activeCost s ≤ fee C S := by
    rw [total,fee]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    exact Finset.sum_le_sum (fun x _ => dominate C full ok x)
  obtain ⟨bs,cov,sz⟩ := size_code C terminal full ok
  exact ⟨s,ok,limit,bs,cov,by omega⟩

/-- Reordering a given short trace by a stable partition adds at most
the full charge of the seam at *every* prefix. -/
theorem stable (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    (fs : List Face) (perm : fs.Perm (List.ofFn C.faces)) (k : Nat)
    (old : ∀ a b, fs = a ++ b → Short a k)
    (p : Face → Bool) (S : Finset Nat) (sep : Separates fs p S)
    (read todo : List Face)
    (cut : fs.filter p ++ fs.filter (fun F => !p F) = read ++ todo) :
    Short read (k + fee C S) := by
  have full : (read ++ todo).Perm (List.ofFn C.faces) := by
    rw [← cut]
    exact (List.filter_append_perm p fs).trans perm
  obtain ⟨s,ok⟩ := run C full
  obtain ⟨a,b,h,keep⟩ := carry fs p S sep read todo cut
  obtain ⟨t,ok',small,_⟩ := old a b h
  have upper : activeCost s ≤ activeCost t + fee C S := by
    apply total_le C full ok
    intro x hx n
    obtain ⟨left,right⟩ := both C full ok hx
    exact transfer ok ok' hx ((keep x n).resolve_right (not_or.mpr ⟨left,right⟩))
  obtain ⟨bs,cov,sz⟩ := size_code C terminal full ok
  exact ⟨s,ok,by omega,bs,cov,by omega⟩

/-- One short order exists with the first part of the cut entirely
before the second. The boundary code at the cut may be shorter still. -/
theorem prescribed (oracle : SeparatorInput.WeightedPlanarSeparator)
    (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    (p : Face → Bool) (S : Finset Nat) (sep : Separates (List.ofFn C.faces) p S) :
    ∃ L R : List Face,
      L.Perm ((List.ofFn C.faces).filter p) ∧
      R.Perm ((List.ofFn C.faces).filter (fun F => !p F)) ∧
      (L ++ R).Perm (List.ofFn C.faces) ∧ Short L (fee C S) ∧
      ∀ read todo : List Face, L ++ R = read ++ todo →
        Short read ((220^2*(v+1)).sqrt + fee C S) := by
  have cuts := SeparatorInput.host oracle C terminal
    (fun x => cost (simpleDegree C.ledger.sealed x)) (by intro i _;simp [cost])
  obtain ⟨fs,perm,order⟩ := bounded_codes C terminal C.ledger.sealed
    (fun i _ h _ => ShortBoundary.seen C i h) (ShortBoundary.hostMass C terminal) cuts
  have seam : Separates fs p S := by
    intro x n
    obtain ⟨b,h⟩ := sep x n
    exact ⟨b,fun F m => h F (perm.mem_iff.mp m)⟩
  refine ⟨_,_,perm.filter p,perm.filter _,(List.filter_append_perm p fs).trans perm,
    at_cut C terminal fs perm p S seam,stable C terminal fs perm _ ?_ p S seam⟩
  intro a b h
  obtain ⟨s,ok,bs,cov,sz,limit⟩ := order a b h
  have small := Nat.le_sqrt.mpr limit
  exact ⟨s,ok,small,bs,cov,by omega⟩

end Recognition.SeamOrder

namespace Recognition.SeamOrder
open PlanarDegrees.Frontier PlanarDegrees.Topology OverlayCoverage

variable {v f : Nat} {α β : Type} [DecidableEq α]

/-- Vertex labels incident to a face on each side of the given cut. -/
def mixed (fn : β → List α) (rd todo : List β) :=
  (rd.flatMap fn).toFinset ∩ (todo.flatMap fn).toFinset

omit [DecidableEq α] in
private theorem event_label {fn : β → List α} {rename : α → Nat} {encode : β → Face}
    {fs : List β} (corn : ∀ F ∈ fs, ∀ x ∈ corners (encode F), ∃ a ∈ fn F, rename a = x)
    {x : Nat} (h : events x (fs.map encode) ≠ []) :
    ∃ a ∈ fs.flatMap fn, rename a = x := by
  obtain ⟨e,m⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨u,t⟩ := List.mem_filter.mp m
  obtain ⟨A,a,eh⟩ := List.mem_flatMap.mp u
  obtain ⟨F,b,rfl⟩ := List.mem_map.mp a
  have c : x ∈ corners (encode F) := by
    simp only [Face.sides,List.mem_cons,List.not_mem_nil,or_false] at eh
    rcases eh with rfl|rfl|rfl <;> simp [touches] at t <;> simp [corners] <;> tauto
  obtain ⟨z,mem,eq⟩ := corn F b x c
  exact ⟨z,List.mem_flatMap.mpr ⟨F,b,mem⟩,eq⟩

private theorem used {fn : β → List α} {rd todo : List β}
    {a : α} (ha : a ∈ mixed fn rd todo) : a ∈ (rd ++ todo).flatMap fn := by
  rw [List.flatMap_append]
  exact List.mem_append_left _ (List.mem_toFinset.mp (Finset.mem_inter.mp ha).1)

/-- A list of faces in external labels can be priced before running
the search. Only corners, up to reordering, need to be related. -/
theorem mixed_weight (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    (fn : β → List α) (rename : α → Nat) (encode : β → Face) (rd todo : List β)
    (perm : ((rd ++ todo).map encode).Perm (List.ofFn C.faces))
    (inj : Set.InjOn rename {x | x ∈ (rd ++ todo).flatMap fn})
    (corn : ∀ F ∈ rd ++ todo, ∀ x ∈ corners (encode F), ∃ a ∈ fn F, rename a = x)
    (k : Nat) (bound : (∑ a ∈ mixed fn rd todo, cost (simpleDegree C.ledger.sealed (rename a))) ≤ k) :
    Short (rd.map encode) k := by
  rw [List.map_append] at perm
  obtain ⟨s,ok⟩ := run C perm
  have sub : names s ⊆ (mixed fn rd todo).image rename := by
    intro x hx
    obtain ⟨l,r⟩ := both C perm ok hx
    obtain ⟨a,h,ea⟩ := event_label (fn:=fn) (rename:=rename)
      (fun A u => corn A (List.mem_append_left _ u)) l
    obtain ⟨b,g,eb⟩ := event_label (fn:=fn) (rename:=rename)
      (fun A u => corn A (List.mem_append_right _ u)) r
    have e : a = b := inj (by simp only [Set.mem_ofPred_eq,List.flatMap_append,List.mem_append];exact .inl h)
      (by simp only [Set.mem_ofPred_eq,List.flatMap_append,List.mem_append];exact .inr g)
      (ea.trans eb.symm)
    subst b
    exact Finset.mem_image.mpr ⟨a,Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h,List.mem_toFinset.mpr g⟩,ea⟩
  have cut : activeCost s ≤ k := by
    rw [total]
    refine le_trans (Finset.sum_le_sum (fun x _ => dominate C perm ok x)) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)) ?_
    rw [Finset.sum_image (fun _ a _ b => inj (used a) (used b))]
    exact bound
  obtain ⟨bs,cov,sz⟩ := size_code C terminal perm ok
  exact ⟨s,ok,cut,bs,cov,by omega⟩

/-- Bounding the number of shared labels alone suffices for the stacked
family. Even the total host edge count bounds each individual degree. -/
theorem mixed_count (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    (fn : β → List α) (rename : α → Nat) (encode : β → Face) (rd todo : List β)
    (perm : ((rd ++ todo).map encode).Perm (List.ofFn C.faces))
    (inj : Set.InjOn rename {x | x ∈ (rd ++ todo).flatMap fn})
    (corn : ∀ F ∈ rd ++ todo, ∀ x ∈ corners (encode F), ∃ a ∈ fn F, rename a = x)
    (k : Nat) (bound : (mixed fn rd todo).card ≤ k) :
    Short (rd.map encode) (k * cost (6*(v+1))) := by
  apply mixed_weight C terminal fn rename encode rd todo perm inj corn
  obtain ⟨G,_,_⟩ := C.gluing
  have h := G.incidence_count
  have le (a : α) : simpleDegree C.ledger.sealed (rename a) ≤ 6*(v+1) :=
    List.countP_le_length.trans (by omega)
  refine le_trans (Finset.sum_le_sum (fun a _ => mono (le a))) ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ bound

/-- Count the two incident sides of a triangle containing x. -/
private theorem twice (F : Face) (x : Nat) :
    ((F.sides.map Event.edge).countP (touches · x)) =
    if x ∈ corners F then 2 else 0 := by
  have xy := F.xy
  have yz := F.yz
  simp only [Face.sides,List.map_cons,List.map_nil,List.countP_cons,List.countP_nil,
    touches,Bool.or_eq_true,beq_iff_eq,corners,List.mem_cons,List.not_mem_nil,or_false]
  split_ifs <;> omega

/-- In a closed trace, each stored edge is seen twice. -/
private theorem doubled (C : ClosedTrace v f) :
    ((sideTrace C.faces).map Event.edge).Perm (C.ledger.sealed ++ C.ledger.sealed) := by
  apply List.perm_iff_count.mpr
  intro e
  have pair := paired_iff_closed.mpr ⟨_,C.accepted,C.closed⟩ e
  have h := (replay_accurate C.accepted).sealed e
  simp only [List.count_append, (inventory_counts C.accepted).2.1.count, h]
  change occurrences (sideTrace C.faces) e = _
  split <;> omega

/-- Every appearance of the encoded corner is accounted for by an
appearance of a source label. This uses only membership, so it remains
an upper bound even when the source list repeats a corner. -/
private theorem degree_labels (C : ClosedTrace v f)
    (fn : β → List α) (rename : α → Nat) (encode : β → Face) (fs : List β)
    (perm : (fs.map encode).Perm (List.ofFn C.faces))
    (inj : Set.InjOn rename {x | x ∈ fs.flatMap fn})
    (corn : ∀ F ∈ fs, ∀ x ∈ corners (encode F), ∃ a ∈ fn F, rename a = x)
    {a : α} (mem : a ∈ fs.flatMap fn) :
    simpleDegree C.ledger.sealed (rename a) ≤ (fs.flatMap fn).count a := by
  have each (F) (m : F ∈ fs) :
      ((encode F).sides.map Event.edge).countP (touches · (rename a)) ≤
        2 * (fn F).count a := by
    rw [twice]
    split
    · rename_i hx
      obtain ⟨b,h,eq⟩ := corn F m _ hx
      have ba : b = a := inj (List.mem_flatMap.mpr ⟨F,m,h⟩) mem eq
      have pos := List.count_pos_iff.mpr (show a ∈ fn F by rwa [←ba])
      omega
    · exact Nat.zero_le _
  have whole (L : List β) (sub : L ⊆ fs) :
      (((L.map encode).flatMap Face.sides).map Event.edge).countP (touches · (rename a)) ≤
        2 * (L.flatMap fn).count a := by
    induction L with
    | nil => simp
    | cons F L ih =>
      have h := each F (sub (by simp))
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [List.map_cons,List.flatMap_cons,List.map_append,List.countP_append,
        List.flatMap_cons,List.count_append,Nat.mul_add]
      exact Nat.add_le_add h tail
  have full := whole fs (fun _ m => m)
  have h : (List.ofFn C.faces).flatMap Face.sides = sideTrace C.faces := by
    rw [List.ofFn_eq_map,List.flatMap_map];rfl
  rw [((perm.flatMap_right Face.sides).map Event.edge).countP_eq _,h,
    (doubled C).countP_eq _,List.countP_append] at full
  unfold simpleDegree
  omega

/-- Bound the decoder at a prescribed prefix using only the source
face list. No separate degree correspondence hypothesis is required. -/
theorem mixed_occurrences (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    (fn : β → List α) (rename : α → Nat) (encode : β → Face) (rd todo : List β)
    (perm : ((rd ++ todo).map encode).Perm (List.ofFn C.faces))
    (inj : Set.InjOn rename {x | x ∈ (rd ++ todo).flatMap fn})
    (corn : ∀ F ∈ rd ++ todo, ∀ x ∈ corners (encode F), ∃ a ∈ fn F, rename a = x)
    (k : Nat) (bound : (∑ a ∈ mixed fn rd todo, cost (((rd ++ todo).flatMap fn).count a)) ≤ k) :
    Short (rd.map encode) k := by
  apply mixed_weight C terminal fn rename encode rd todo perm inj corn
  refine le_trans (Finset.sum_le_sum ?_) bound
  intro a ha
  exact mono (degree_labels C fn rename encode _ perm inj corn (used ha))

end Recognition.SeamOrder
