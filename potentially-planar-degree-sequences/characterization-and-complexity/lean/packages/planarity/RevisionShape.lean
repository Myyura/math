import RevisionRankRows
import RevisionSeparated

/-! Equation (common) of §3.4. A table is divided into a fixed prefix,
the item interval, the root interval, and all later vertices. At every
round the lengths, fresh offset, tests, and the other three blocks are
independent of the item weights. -/
namespace Recognition.RevisionShape
open Reduction EliminationResult RevisionBase RevisionMatching
open RevisionRank (itemCode)

private theorem extent (I : Instance) : startI I + 3*I.bins + I.bins = s I := by
  unfold startI startX3 startX2 startY startX1 startX0 startA s
  omega

/-- The selection bit is constant throughout the whole item interval. -/
private def Acts (I : Instance) (t : Test) (b : Bool) : Prop :=
  ∀ (T : Table), s I ≤ T.fresh → ∀ x, startI I ≤ x → x < startI I + 3*I.bins →
    (selectedLabels T t).contains x = b

private theorem acts_full (I : Instance) : Acts I full false := by
  intro T _ x _ _
  simp [selectedLabels,full]

private theorem side_bit (I : Instance) (h : Valid I) (c : Nat) (hc : c < 8)
    (b : Bool) (x : Nat) (lo : startI I ≤ x) (hi : x < startI I + 3*I.bins) :
    x ∈ Side (inst I h) c b ↔ (c == 4 && b) = true := by
  have cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  cases b
  · rw [left_mem _ _ hc]
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [RevisionBase.left,width] <;>
      unfold startI startX3 startX2 startY startX1 startX0 startA at * <;> omega
  · rw [right_mem _ _ hc]
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [RevisionBase.right,width] <;>
      simp only [startR,startI,startX3,startX2,startY,startX1,startX0,startA] at * <;> omega

private theorem acts_side (I : Instance) (h : Valid I) (c : Nat) (hc : c < 8) (b : Bool) :
    Acts I ⟨b,matchingClass (inst I h) c⟩ (c == 4 && b) := by
  intro T hf x lo hi
  have hx : x < s I := by have := extent I; omega
  have hm : x ∉ (matchingClass (inst I h) c).map Mark.marker := by
    intro e
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp e
    have ge := (marker_bounds _ (List.mem_filter.mp ha).1).2.1
    change fullOrder (q I).length ≤ a.marker at ge
    rw [q_length _ h,fullOrder] at ge
    omega
  have hn (l : Nat) : x ∉ List.range' T.fresh l := by
    intro e
    obtain ⟨i,_,e⟩ := List.mem_range'.mp e
    omega
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  simp only [selectedLabels,List.mem_append,hm,hn,false_or,or_false]
  exact side_bit I h c hc b x lo hi

def bits : List Bool :=
  [false,false,false, false,false,false,false,false,false,false,false,false,true,
   false,false,false,false,false,false]

private theorem acts_program (I : Instance) (h : Valid I) :
    List.Forall₂ (Acts I) (program (inst I h)) bits := by
  let g := matchingClass (inst I h)
  have tests : program (inst I h) = [full,full,full,
      ⟨false,g 0⟩,⟨true,g 0⟩,⟨false,g 1⟩,⟨true,g 1⟩,⟨false,g 2⟩,⟨true,g 2⟩,
      ⟨true,g 3⟩,⟨false,g 3⟩,⟨false,g 4⟩,⟨true,g 4⟩,⟨false,g 5⟩,⟨true,g 5⟩,
      ⟨false,g 6⟩,⟨true,g 6⟩,⟨false,g 7⟩,⟨true,g 7⟩] := by
    unfold program rounds
    rw [colours,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl]
    rfl
  rw [tests,bits]
  refine .cons (acts_full _) (.cons (acts_full _) (.cons (acts_full _) ?_))
  refine .cons (acts_side _ h 0 (by decide) false) (.cons (acts_side _ h 0 (by decide) true) ?_)
  refine .cons (acts_side _ h 1 (by decide) false) (.cons (acts_side _ h 1 (by decide) true) ?_)
  refine .cons (acts_side _ h 2 (by decide) false) (.cons (acts_side _ h 2 (by decide) true) ?_)
  refine .cons (acts_side _ h 3 (by decide) true) (.cons (acts_side _ h 3 (by decide) false) ?_)
  refine .cons (acts_side _ h 4 (by decide) false) (.cons (acts_side _ h 4 (by decide) true) ?_)
  refine .cons (acts_side _ h 5 (by decide) false) (.cons (acts_side _ h 5 (by decide) true) ?_)
  refine .cons (acts_side _ h 6 (by decide) false) (.cons (acts_side _ h 6 (by decide) true) ?_)
  exact .cons (acts_side _ h 7 (by decide) false) (.cons (acts_side _ h 7 (by decide) true) .nil)

def scale (bs : List Bool) (d : Nat) := bs.foldl (fun d b => 2*d-b.toNat) d

theorem item_degree (w : Nat) : scale bits (5+4*w) = itemCode w := by
  simp only [scale,bits,List.foldl,Bool.toNat_false,Bool.toNat_true,Nat.sub_zero,itemCode]
  omega

/-- Update a block at its original offset using the full list of selected
labels. In particular, splitting the table does not renumber the items. -/
private def bump (labels : List Nat) (j : Nat) (xs : List Nat) :=
  (xs.zipIdx j).map fun (d,v) => 2*d - (labels.contains v).toNat

private theorem bump_len (l : List Nat) (j : Nat) (xs : List Nat) :
    (bump l j xs).length = xs.length := by simp [bump]

private theorem bump_le (l : List Nat) (j : Nat) (xs : List Nat)
    (C : Nat) (h : ∀ d∈xs, d ≤ C) : ∀ d∈bump l j xs, d ≤ 2*C := by
  intro d hd
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := List.mem_map.mp hd
  have := h u (List.fst_mem_of_mem_zipIdx hu)
  simp only
  omega

private theorem bump_gt (l : List Nat) (j : Nat) (xs : List Nat)
    (z : Nat) (h : ∀ d∈xs, z < d) : ∀ d∈bump l j xs, 2*z < d := by
  intro d hd
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := List.mem_map.mp hd
  have := h u (List.fst_mem_of_mem_zipIdx hu)
  have := Bool.toNat_le (l.contains v)
  simp only
  omega

private theorem bump_item {I : Instance} {t : Test} {b : Bool} (act : Acts I t b)
    (T : Table) (hf : s I ≤ T.fresh) (xs : List Nat) (len : xs.length = 3*I.bins) :
    bump (selectedLabels T t) (startI I) xs = xs.map fun d => 2*d-b.toNat := by
  unfold bump
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map,List.getElem_zipIdx]
  rw [act T hf _ (by omega) (by simp at h1; omega)]

private theorem step {I : Instance} {t : Test} {b : Bool} (act : Acts I t b)
    (P R E : List Nat) (f : Nat) (hp : P.length = startI I) (hr : R.length = I.bins)
    (hf : s I ≤ f) (xs : List Nat) (len : xs.length = 3*I.bins) :
    let l := selectedLabels ⟨[],f⟩ t
    let n := s I + E.length
    let P' := bump l 0 P
    let R' := bump l (startI I + 3*I.bins) R
    let E' := bump l (s I) E ++ List.replicate (2*n-4-t.group.length) 3
    layer ⟨P ++ xs ++ R ++ E,f⟩ t =
      ⟨P' ++ xs.map (fun d => 2*d-b.toNat) ++ R' ++ E',n⟩ := by
  have eq : (P ++ xs ++ R ++ E).length = s I + E.length := by
    simp only [List.length_append,hp,len,hr,extent]
  let l := selectedLabels ⟨[],f⟩ t
  have l_eq : selectedLabels ⟨P ++ xs ++ R ++ E,f⟩ t = l := rfl
  have xs_eq := bump_item act ⟨[],f⟩ hf xs len
  simp only [bump] at xs_eq
  simp only [layer,l_eq,eq]
  simp only [raised,List.zipIdx_append,List.map_append,
    Nat.zero_add,hp,len,hr,extent,bump,l,xs_eq,List.append_assoc]

private theorem factor {I : Instance} {ts : List Test} {bs : List Bool}
    (hist : List.Forall₂ (Acts I) ts bs)
    (P R E : List Nat) (f C z : Nat) (hp : P.length = startI I) (hr : R.length = I.bins)
    (hf : s I ≤ f) (hc : 3 ≤ C) (bg : ∀ d∈P++E, d ≤ C) (root : ∀ d∈R, z < d) :
    ∃ P' R' E' : List Nat, R'.length = I.bins ∧
      (∀ d∈P'++E', d ≤ 2^ts.length*C) ∧ (∀ d∈R', 2^ts.length*z < d) ∧
      ∀ xs : List Nat, xs.length = 3*I.bins →
        (ts.foldl layer ⟨P ++ xs ++ R ++ E,f⟩).degrees =
          P' ++ xs.map (scale bs) ++ R' ++ E' := by
  induction hist generalizing P R E f C z with
  | nil =>
    refine ⟨P,R,E,hr,by simpa using bg,by simpa using root,?_⟩
    intro xs _
    simp [show scale [] = id by rfl]
  | @cons t b ts bs act _ ih =>
    let l := selectedLabels ⟨[],f⟩ t
    let n := s I + E.length
    let P' := bump l 0 P
    let R' := bump l (startI I + 3*I.bins) R
    let E' := bump l (s I) E ++ List.replicate (2*n-4-t.group.length) 3
    have bg' (d) (hd : d∈P'++E') : d ≤ 2*C := by
      rcases List.mem_append.mp hd with hd|hd
      · exact bump_le _ _ _ C (fun x hx => bg x (List.mem_append_left _ hx)) d hd
      rcases List.mem_append.mp hd with hd|hd
      · exact bump_le _ _ _ C (fun x hx => bg x (List.mem_append_right _ hx)) d hd
      have := List.eq_of_mem_replicate hd
      omega
    have rt' : ∀ d∈R', 2*z < d := bump_gt _ _ _ _ root
    obtain ⟨A,B,D,hB,hbg,hrt,eq⟩ := ih P' R' E' n (2*C) (2*z)
      ((bump_len _ _ _).trans hp) ((bump_len _ _ _).trans hr)
      (Nat.le_add_right _ _) (by omega) bg' rt'
    refine ⟨A,B,D,hB,?_,?_,?_⟩
    · simpa only [List.length_cons,pow_succ,mul_assoc] using hbg
    · simpa only [List.length_cons,pow_succ,mul_assoc] using hrt
    · intro xs len
      rw [List.foldl_cons,step act P R E f hp hr hf xs len]
      have h := eq (xs.map (fun d => 2*d-b.toNat)) (by simp [len])
      rw [List.map_map] at h
      exact h

private def front (I : Instance) :=
  core I.bins ++ List.replicate (3*I.bins + 2*mass I) 4 ++
  List.replicate (3*I.bins) 3 ++ List.replicate (2*mass I) 4

private theorem front_len (I : Instance) : (front I).length = startI I := by
  simp only [front,List.length_append,List.length_replicate,core_length,startI,startX3,
    startX2,startY,startX1,startX0,startA]
  omega

private theorem front_le (I : Instance) (h : Valid I) : ∀ d∈front I ++ [], d ≤ 10 := by
  intro d hd
  simp only [List.append_nil,front,List.mem_append,List.mem_replicate] at hd
  rcases hd with ((h'|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩
  · exact (core_bounds _ h.1 _ h').2
  all_goals decide

/-- A different valid weight vector changes neither the physical marker
labels nor their groups. The only data needed are m and B. -/
private theorem program_same {m B : Nat} {u v : List Nat} (hu : Valid ⟨u,m,B⟩)
    (hv : Valid ⟨v,m,B⟩) : program (inst _ hu) = program (inst _ hv) := by
  have he : (inst _ hu).degrees.length = (inst _ hv).degrees.length :=
    (q_length _ hu).trans (q_length _ hv).symm
  unfold program rounds matchingClass markers
  rw [he]
  rfl

private theorem output {m B : Nat} {u : List Nat} (hu : Valid ⟨u,m,B⟩)
    (v : List Nat) (hv : Valid ⟨v,m,B⟩) :
    let I : Instance := ⟨u,m,B⟩
    row (inst _ hv) =
    ((program (inst _ hu)).foldl layer
      ⟨front I ++ v.map (fun w => 5+4*w) ++ List.replicate m (12+4*B) ++ [],s I⟩).degrees := by
  dsimp only
  rw [row,program_same hv hu,List.append_nil]
  have shift (ts : List Test) (d : List Nat) (f : Nat) :
      ((full::ts).foldl layer ⟨d,0⟩).degrees = ((full::ts).foldl layer ⟨d,f⟩).degrees := by
    rw [List.foldl_cons,List.foldl_cons, show layer ⟨d,0⟩ full = layer ⟨d,f⟩ full by
      simp [layer,selectedLabels,full]]
  exact shift (full :: full :: rounds (inst _ hu)) (q ⟨v,m,B⟩) (s ⟨u,m,B⟩)

private theorem item_map (ws : List Nat) :
    (ws.map (fun w => 5+4*w)).map (scale bits) = ws.map itemCode := by
  have compose (f g h : Nat → Nat) (eq : ∀ i, f (g i) = h i) :
      (ws.map g).map f = ws.map h := by
    rw [List.map_map]
    apply List.map_congr_left
    exact fun x _ => eq x
  exact compose (scale bits) (fun w => 5+4*w) itemCode item_degree

/-- General version of equation (common). A single valid vector witnesses
that the parameter pair m,B is feasible. The same fixed entries then work
for every valid vector with these parameters. -/
theorem common {m B : Nat} {u : List Nat} (hu : Valid ⟨u,m,B⟩) :
    ∃ roots bg : List Nat, roots.length = m ∧
      (∀ x∈roots, 2^19 * (11+4*B) < x) ∧
      (∀ x∈bg, x ≤ 2^19*10) ∧
      bg.length + 4*m ≤ 3^19*(4*m*B+14*m+3) ∧
      ∀ (w : List Nat) (h : Valid ⟨w,m,B⟩),
        (row (inst ⟨w,m,B⟩ h)).Perm (roots ++ bg ++ w.map itemCode) := by
  let I : Instance := ⟨u,m,B⟩
  obtain ⟨P,R,E,hr,hbg,hrt,hout⟩ := factor (acts_program I hu) (front I)
    (List.replicate m (12+4*B)) [] (s I) 10 (11+4*B) (front_len _)
    (List.length_replicate) le_rfl (by decide) (front_le _ hu)
    (fun d hd => by rw [List.eq_of_mem_replicate hd]; omega)
  have lin := linear (inst I hu) (colours _ _)
  rw [lin.1] at hbg hrt
  have perm (w : List Nat) (h : Valid ⟨w,m,B⟩) :
      (row (inst ⟨w,m,B⟩ h)).Perm (R ++ (P++E) ++ w.map itemCode) := by
    have len : w.length = 3*I.bins := h.2.1
    have e := hout (w.map (fun w => 5+4*w)) (by simpa using len)
    rw [item_map] at e
    rw [output hu w h,e,←Multiset.coe_eq_coe]
    simp only [←Multiset.coe_add]
    ac_rfl
  refine ⟨R,P++E,hr,hrt,hbg,?_,perm⟩
  have bound := lin.2.2
  have hl : (row (inst I hu)).length = (P++E).length + 4*m := by
    have len : u.length = 3*m := hu.2.1
    have l := (perm u hu).length_eq
    change R.length = m at hr
    rw [List.length_append,List.length_append,List.length_map,len,hr] at l
    rw [l]
    omega
  rw [hl,show (inst I hu).degrees.length = s I from q_length _ hu] at bound
  unfold s mass at bound
  simpa only [I,mul_assoc,mul_comm,mul_left_comm] using bound

private theorem feasible (k : Nat) (hk : 0 < k) :
    Valid ⟨List.replicate k (18*k) ++ List.replicate (2*k) (17*k),k,52*k⟩ := by
  simp only [Valid,List.length_append,List.length_replicate,List.sum_append,
    List.sum_replicate,smul_eq_mul,List.mem_append,List.mem_replicate]
  refine ⟨hk,by omega,by ring,?_⟩
  intro w hw
  rcases hw with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega

/-- The specialization used by Corollary 3.4. -/
theorem shape (k : Nat) (hk : 0 < k) :
    ∃ roots bg : List Nat, roots.length = k ∧
      (∀ x∈roots, itemCode (20*k) ≤ x) ∧
      (∀ x∈bg, x ≤ 2^19*10) ∧
      bg.length + 4*k ≤ 3^19*(4*k*(52*k)+14*k+3) ∧
      ∀ (w : List Nat) (h : Valid ⟨w,k,52*k⟩),
        (row (inst ⟨w,k,52*k⟩ h)).Perm (roots ++ bg ++ w.map itemCode) := by
  obtain ⟨roots,bg,len,large,small,size,perm⟩ := common (feasible k hk)
  refine ⟨roots,bg,len,?_,small,size,perm⟩
  intro x hx
  have := large x hx
  unfold itemCode
  omega

end Recognition.RevisionShape
