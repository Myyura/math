import EliminationResult
import Promise

/-! The whole-side tests of §3.3.  No binary addresses are used here.
The indexing of an edge of the input is only a way to reserve a marker.
In the recovered map its two neighbours can be different from that edge's
two endpoints. -/
namespace Recognition.RevisionMatching
open Reduction Layers Rigidity Stacking EliminationResult
open EliminationResult.Prescription

/-- With the order Q,A,X₀,X₁,Y₁,Y₂,Y₃,X₂,X₃,I,R, class 3 has
the reverse numerical orientation. Its first test still probes X₃. -/
def sides (c : Nat) (g : List Mark) : List Test :=
  if c = 3 then [⟨true,g⟩, ⟨false,g⟩] else bothSides g

def rounds (I : Prescription) : List Test :=
  (List.range I.colours).flatMap fun c => sides c (matchingClass I c)

def program (I : Prescription) := full :: full :: full :: rounds I

def row (I : Prescription) := ((program I).foldl layer ⟨I.degrees,0⟩).degrees

theorem sides_mem {c : Nat} {g : List Mark} {q : Test} :
    q ∈ sides c g ↔ q.group = g := by
  rcases q with ⟨b,q⟩
  cases b <;> by_cases h : c = 3 <;> simp [sides,bothSides,h]

theorem included (I : Prescription) : rounds I ⊆ tests I := by
  intro t h
  obtain ⟨c,hc,ht⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨c,hc,List.mem_append_left _ ?_⟩
  rcases t with ⟨b,g⟩
  have : g = matchingClass I c := sides_mem.mp ht
  cases b <;> simp [bothSides,this]

theorem num_rounds (I : Prescription) : (program I).length = 3 + 2 * I.colours := by
  have s (c : Nat) (g : List Mark) : (sides c g).length = 2 := by
    unfold sides; split <;> rfl
  simp [program,rounds,List.length_flatMap, s,List.map_const']
  omega

theorem linear (I : Prescription) (h : I.colours = 8) :
    (program I).length = 19 ∧ I.degrees.length ≤ (row I).length ∧
      (row I).length ≤ I.degrees.length * 3^19 := by
  have len : (program I).length = 19 := by rw [num_rounds,h]
  refine ⟨len,?_,by rw [← len]; exact order_bound (program I) ⟨I.degrees,0⟩⟩
  have ge (ts : List Test) (T : Table) :
      T.degrees.length ≤ (ts.foldl layer T).degrees.length := by
    induction ts generalizing T with
    | nil => exact Nat.le_refl _
    | cons t ts ih => exact (layer_ge T t).trans (ih _)
  exact ge (program I) ⟨I.degrees,0⟩

theorem valid (I : Prescription) (h : BaseValid I) : TableValid (row I) :=
  valid_subset I h _ (included I)

private theorem mark_inj (I : Prescription) {a b : Mark} (ha : a ∈ markers I)
    (hb : b ∈ markers I) (e : a.marker = b.marker) : a = b := by
  obtain ⟨⟨x,i⟩,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨y,j⟩,hj,rfl⟩ := List.mem_map.mp hb
  have ei := List.mem_zipIdx' hi
  have ej := List.mem_zipIdx' hj
  have : i = j := Nat.add_left_cancel e
  subst j
  have : x = y := ei.2.trans ej.2.symm
  subst y
  rfl

/-- Each marker gets a different neighbour on the tested side. -/
def Hits (adj : Nat → Nat → Prop) (t : Test) : Prop :=
  ∃ f : Mark → Nat, (∀ a ∈ t.group, f a ∈ t.group.map (endpoint t.side) ∧ adj a.marker (f a)) ∧
    ∀ a ∈ t.group, ∀ b ∈ t.group, f a = f b → a = b

private theorem flip_tri {xs} (M : Model xs) {x y z} (f : M.triangle x y z) :
    M.triangle y x z := by
  obtain ⟨a,b,c,hx,hy,hz,F⟩ := f
  exact ⟨b,a,c,hy,hx,hz,M.map.flip F⟩

private theorem cycle_tri {xs} (M : Model xs) {x y z} (f : M.triangle x y z) :
    M.triangle z x y := by
  obtain ⟨a,b,c,hx,hy,hz,F⟩ := f
  exact ⟨c,a,b,hz,hx,hy,M.map.rot (M.map.rot F)⟩

theorem hit_step {A : Table} {t : Test} {R : Model (layer A t).degrees}
    (s : Step A t R) (inj : ∀ a ∈ t.group, ∀ b ∈ t.group, a.marker = b.marker → a = b)
    (ind : ∀ a ∈ t.group, ∀ b ∈ t.group, ¬ s.base.edge a.marker b.marker)
    (aux : ∀ i j, A.fresh ≤ i → A.fresh ≤ j → ¬ s.base.edge i j) :
    Hits s.base.edge t := by
  classical
  let L := selectedLabels A t
  have sel (a : Mark) (ha : a ∈ t.group) : a.marker ∈ L :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have back {u v} (hu : u ∈ L) (hv : v ∈ L) :=
    (s.edges _ _ (s.selectedBound _ hu) (s.selectedBound _ hv)).mpr
  have ex (a : Mark) (ha : a ∈ t.group) : ∃ x, x ∈ t.group.map (endpoint t.side) ∧
      x ∈ L ∧ s.base.edge a.marker x ∧ ∃ z ∈ L, R.triangle x a.marker z := by
    have ma := sel a ha
    obtain ⟨j,hj,k,hk,f⟩ := s.vacancy _ ma
    obtain ⟨aj,ak,jk⟩ := face_edges R f
    have inspect (v : Nat) (hv : v ∈ L) (e : R.edge a.marker v) :
        v ∈ t.group.map (endpoint t.side) ∨ A.fresh ≤ v := by
      rcases List.mem_append.mp hv with h | h
      · rcases List.mem_append.mp h with m | g
        · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp m
          exact False.elim (ind a ha b hb (back ma hv e))
        · exact Or.inl g
      · obtain ⟨i,_,rfl⟩ := List.mem_range'.mp h
        exact Or.inr (Nat.le_add_right ..)
    rcases inspect j hj aj with h | h
    · exact ⟨j,h,hj,back ma hj aj,k,hk,flip_tri R f⟩
    rcases inspect k hk ak with g | g
    · exact ⟨k,g,hk,back ma hk ak,j,hj,cycle_tri R f⟩
    exact False.elim (aux _ _ h g (back hj hk jk))
  let f := fun a => if h : a ∈ t.group then (ex a h).choose else 0
  have spec (a : Mark) (ha : a ∈ t.group) :
      f a ∈ t.group.map (endpoint t.side) ∧ f a ∈ L ∧ s.base.edge a.marker (f a) ∧
      ∃ z ∈ L, R.triangle (f a) a.marker z := by
    simp only [f,dite_eq_left ha]
    exact (ex a ha).choose_spec
  refine ⟨f,fun a ha => ⟨(spec a ha).1,(spec a ha).2.2.1⟩,?_⟩
  intro a ha b hb eq
  obtain ⟨_,hx,_,u,hu,fa⟩ := spec a ha
  obtain ⟨_,_,_,v,hv,fb⟩ := spec b hb
  rw [← eq] at fb
  rcases s.uniqueOld _ _ _ _ _ (s.selectedBound _ hx) (s.selectedBound _ (sel a ha))
    (s.selectedBound _ hu) (s.selectedBound _ (sel b hb)) (s.selectedBound _ hv) fa fb with h | h
  · exact inj a ha b hb h.1
  · have e := (face_edges R fb).2.2
    rw [← h.1] at e
    exact False.elim (ind b hb a ha (back (sel b hb) (sel a ha) e))

private theorem schedule_hits (I : Prescription) (fixed : Nat → Nat → Prop)
    {A R qs Z S} (h : Trail A R qs Z S) (sub : qs ⊆ tests I)
    (room : limit I ≤ A.fresh ∧ A.fresh ≤ A.degrees.length)
    (preserve : ∀ i j, i < limit I → j < limit I → (R.edge i j ↔ fixed i j))
    (markers : ∀ a ∈ markers I, ∀ b ∈ markers I, ¬ fixed a.marker b.marker)
    (aux : ∀ i j, A.fresh ≤ i → A.fresh ≤ j → ¬ R.edge i j) :
    ∀ t ∈ qs, Hits fixed t := by
  induction h with
  | nil => simp
  | @cons A t qs Z R S s _ ih =>
    have ht : t ∈ tests I := sub (List.mem_cons_self ..)
    have pin {i j} (hi : i < limit I) (hj : j < limit I) : R.edge i j ↔ fixed i j :=
      (s.edges i j (by omega) (by omega)).symm.trans (preserve _ _ hi hj)
    have keep := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) (by
      change limit I ≤ A.degrees.length ∧ A.degrees.length ≤ (layer A t).degrees.length
      rw [layer_order]; omega) (fun _ _ a b => pin a b) s.independent
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h'
    · have src := test_group I ht
      have localPass := hit_step s (fun a ha b hb => mark_inj I (src a ha) (src b hb))
        (fun a ha b hb e => markers a (src a ha) b (src b hb)
          ((preserve _ _ (marker_bounds I (src a ha)).2.2 (marker_bounds I (src b hb)).2.2).mp e)) aux
      obtain ⟨f,ok,inj⟩ := localPass
      refine ⟨f,?_,inj⟩
      intro a ha
      obtain ⟨mem,e⟩ := ok a ha
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
      have endLt := Nat.lt_of_lt_of_le (end_bound I (test_group I ht b hb) q.side) (original_bound I)
      rw [eq] at endLt
      exact ⟨mem,(preserve _ _ (marker_bounds I (test_group I ht a ha)).2.2 endLt).mp e⟩
    · exact keep q h'

/-- The marker indices still enumerate the two sides, now in two
independently chosen orders. This is a perfect matching. -/
def Matched (adj : Nat → Nat → Prop) (g : List Mark) : Prop :=
  ∃ f h : Mark → Nat, (g.map f).Perm (g.map (endpoint false)) ∧
    (g.map h).Perm (g.map (endpoint true)) ∧ ∀ a ∈ g, adj (f a) (h a)

def Matches (I : Prescription) (adj : Nat → Nat → Prop) : Prop :=
  ∀ c, c < I.colours → Matched adj (matchingClass I c)

private theorem side_perm (I : Prescription) (c : Nat) (b : Bool) (f : Mark → Nat)
    (mem : ∀ a ∈ matchingClass I c, f a ∈ (matchingClass I c).map (endpoint b))
    (inj : ∀ a ∈ matchingClass I c, ∀ d ∈ matchingClass I c, f a = f d → a = d) :
    ((matchingClass I c).map f).Perm ((matchingClass I c).map (endpoint b)) := by
  classical
  let g := matchingClass I c
  have nd : g.Nodup := by
    apply List.Nodup.of_map Mark.marker
    apply List.Pairwise.sublist (List.Sublist.map Mark.marker (List.filter_sublist (l := markers I)))
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    simpa [markers,List.getElem_zipIdx] using eq
  have n₁ := nd.map_on inj
  have n₂ := nd.map_on (f := endpoint b) fun a ha d hd => (endpoints_match I c b a d ha hd).1
  have sub : g.map f ⊆ g.map (endpoint b) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact mem a ha
  apply List.perm_iff_count.mpr
  intro x
  change (g.map f).count x = (g.map (endpoint b)).count x
  have iff : x ∈ g.map f ↔ x ∈ g.map (endpoint b) := by
    refine ⟨fun h => sub h,fun hx => ?_⟩
    by_contra out
    have hn : (x :: g.map f).Nodup := .cons out n₁
    have lt := hn.length_le_of_subset (l₂ := g.map (endpoint b))
      (fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ hx) (fun h => sub h))
    simp at lt
  change (g.map f).Nodup at n₁
  change (g.map (endpoint b)).Nodup at n₂
  rw [n₁.count,n₂.count]
  simp only [iff]

private theorem force (I : Prescription) (v : BaseValid I) {Z R S}
    (trail : Trail ⟨degrees I,0⟩ S (program I) Z R) : Matches I S.edge := by
  unfold program at trail
  cases trail with
  | @cons _ _ _ _ _ _ s1 tr1 =>
    cases tr1 with
    | @cons _ _ _ _ _ _ s2 tr2 =>
      cases tr2 with
      | @cons A _ _ Z M3 R s3 rest =>
        let T0 : Table := ⟨degrees I,0⟩
        let n := (degrees I).length
        let n1 := fullOrder n
        let n2 := fullOrder n1
        have l1 : (layer T0 full).degrees.length = n1 := full_length T0
        have l2 : (layer (layer T0 full) full).degrees.length = n2 := (full_length _).trans (congrArg fullOrder l1)
        have protect : limit I ≤ n2 := by
          have room := marker_capacity I v
          change n1+(edges I).length ≤ n1+(2*n1-4)
          exact Nat.add_le_add_left room _
        have baseSmall : n ≤ n1 := Nat.le_add_right .. 
        have inputSmall := original_bound I
        have markerInd : ∀ a ∈ markers I, ∀ b ∈ markers I, ¬ M3.edge a.marker b.marker := by
          intro a ha b hb adj
          have pa := (marker_bounds I ha).2
          have pb := (marker_bounds I hb).2
          have oa : a.marker < n2 := Nat.lt_of_lt_of_le pa.2 protect
          have ob : b.marker < n2 := Nat.lt_of_lt_of_le pb.2 protect
          have low := (s3.edges _ _ (l2 ▸ oa) (l2 ▸ ob)).mpr adj
          exact s2.independent _ _ (l1 ▸ pa.1) (l1 ▸ pb.1) low
        have ok := schedule_hits I M3.edge rest (included I) (by
          constructor
          · change limit I ≤ (layer (layer T0 full) full).degrees.length
            exact l2 ▸ protect
          · change (layer (layer T0 full) full).degrees.length ≤ (layer (layer (layer T0 full) full) full).degrees.length
            exact layer_ge (layer (layer T0 full) full) full) (fun _ _ _ _ => Iff.rfl) markerInd s3.independent
        let adj := fun m v => v < n ∧ M3.edge m v
        have triangle (m : Mark) (hm : m ∈ markers I) :
            ∃ a b c, s2.base.triangle a b c ∧
              ¬ (a < n ∧ b < n ∧ c < n) ∧
              ∀ j, adj m.marker j → j = a ∨ j = b ∨ j = c := by
          have p := (marker_bounds I hm).2
          have hi : m.marker < n2 := Nat.lt_of_lt_of_le p.2 protect
          obtain ⟨a,b,c,_,_,_,f,neighbors⟩ := s2.star m.marker (l1 ▸ p.1) (l2 ▸ hi)
          refine ⟨a,b,c,f,?_,?_⟩
          · rintro ⟨a₀,b₀,c₀⟩
            have := s1.allOld a b c a₀ b₀ c₀ f
            simp [selectedLabels,full] at this
          · intro j h
            have hj : j < n2 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h.1 inputSmall) protect
            exact (neighbors j).mp ((s3.edges _ _ (l2 ▸ hi) (l2 ▸ hj)).mpr h.2)
        intro c hc
        let g := matchingClass I c
        have side (b : Bool) : ∃ f : Mark → Nat, (g.map f).Perm (g.map (endpoint b)) ∧
            ∀ a ∈ g, adj a.marker (f a) := by
          have mem : Test.mk b g ∈ rounds I :=
            List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,sides_mem.mpr rfl⟩
          obtain ⟨f,hf,inj⟩ := ok _ mem
          refine ⟨f,side_perm I c b f (fun a ha => (hf a ha).1) inj,?_⟩
          intro a ha
          obtain ⟨k,kt,e⟩ := List.mem_map.mp (hf a ha).1
          have small := end_bound I (in_class I (c := c) kt).1 b
          change endpoint b k = f a at e
          rw [e] at small
          exact ⟨small,(hf a ha).2⟩
        obtain ⟨f,pf,lf⟩ := side false
        obtain ⟨h,ph,rh⟩ := side true
        refine ⟨f,h,pf,ph,?_⟩
        intro a ha
        have l := lf a ha
        have r := rh a ha
        obtain ⟨u,hu,eu⟩ := List.mem_map.mp (pf.mem_iff.mp (List.mem_map.mpr ⟨a,ha,rfl⟩))
        obtain ⟨w,hw,ew⟩ := List.mem_map.mp (ph.mem_iff.mp (List.mem_map.mpr ⟨a,ha,rfl⟩))
        have ne : f a ≠ h a := by
          rw [← eu,← ew]
          exact (endpoints_match I c false u w hu hw).2
        obtain ⟨x,y,z,F,_,only⟩ := triangle a (in_class I ha).1
        exact (s1.edges _ _ l.1 r.1).mpr (edge_of_corners s2.base F (only _ l) (only _ r) ne)

/-- All matchings hold simultaneously on the induced base. -/
theorem decode (I : Prescription) (v : BaseValid I) (R : Model (row I)) :
    ∃ S : Model I.degrees, Matches I S.edge ∧
      ∀ i j, i < I.degrees.length → j < I.degrees.length → (S.edge i j ↔ R.edge i j) := by
  obtain ⟨S,h⟩ := reverse_run (run_subset I v _ (included I)) R
  exact ⟨S,force I v h,h.induced⟩

def Side (I : Prescription) (c : Nat) (b : Bool) :=
  (matchingClass I c).map (endpoint b)

/-- All candidate edges of each class have a common orientation and
no candidate edge belongs to two distinct classes. -/
structure Separated (I : Prescription) : Prop where
  ordered : ∀ c, c < I.colours → ∀ x ∈ Side I c false, ∀ y ∈ Side I c true, x < y
  apart : ∀ c, c < I.colours → ∀ d, d < I.colours →
    ∀ x ∈ Side I c false, x ∈ Side I d false →
    ∀ y ∈ Side I c true, y ∈ Side I d true → c = d

private theorem markers_nd (I : Prescription) : (markers I).Nodup := by
  apply List.Nodup.of_map Mark.marker
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj eq
  simpa [markers,List.getElem_zipIdx] using eq

private theorem marks_own {I : Prescription} {a : Mark} (h : a ∈ markers I) :
    a ∈ matchingClass I a.edge.color := by simp [matchingClass,h]

private theorem marks_lt {I : Prescription} {a : Mark} (h : a ∈ markers I) :
    a.edge.color < I.colours := (I.increasing _ (marker_bounds I h).1).2.2

private theorem functions (I : Prescription) {adj} (h : Matches I adj) :
    ∃ f : Bool → Mark → Nat,
      (∀ c, c < I.colours → ∀ b, ((matchingClass I c).map (f b)).Perm (Side I c b)) ∧
      ∀ a ∈ markers I, adj (f false a) (f true a) := by
  classical
  have ex (c : Nat) : ∃ k : Bool → Mark → Nat, c < I.colours →
      (∀ b, ((matchingClass I c).map (k b)).Perm (Side I c b)) ∧
      ∀ a ∈ matchingClass I c, adj (k false a) (k true a) := by
    by_cases hc : c < I.colours
    · obtain ⟨f,g,p,q,r⟩ := h c hc
      exact ⟨fun b => if b then g else f,fun _ => ⟨fun b => by cases b; exact p; exact q,r⟩⟩
    exact ⟨fun _ _ => 0,fun hc' => False.elim (hc hc')⟩
  choose k hk using ex
  refine ⟨fun b a => k a.edge.color b a,?_,fun a ha => (hk _ (marks_lt ha)).2 _ (marks_own ha)⟩
  intro c hc b
  refine (List.map_congr_left (g := k c b) ?_) ▸ ?_
  · intro a ha
    simp only [(in_class I ha).2]
  · exact (hk c hc).1 b

private def picked (f : Bool → Mark → Nat) (a : Mark) : Edge :=
  ⟨f false a,f true a,a.edge.color⟩

private def repaired (I : Prescription) (sep : Separated I) (f : Bool → Mark → Nat)
    (pf : ∀ c, c < I.colours → ∀ b, ((matchingClass I c).map (f b)).Perm (Side I c b)) :
    Prescription := by
  have mem (a : Mark) (ha : a ∈ markers I) (b : Bool) : f b a ∈ Side I a.edge.color b :=
    (pf _ (marks_lt ha) b).mem_iff.mp (List.mem_map.mpr ⟨a,marks_own ha,rfl⟩)
  have inj (a : Mark) (ha : a ∈ markers I) (d : Mark) (hd : d ∈ markers I)
      (eq : a.edge.color = d.edge.color) (b : Bool) (e : f b a = f b d) : a = d := by
    let c := a.edge.color
    have nd : (matchingClass I c).Nodup := (markers_nd I).filter _
    have nd' : (Side I c b).Nodup :=
      nd.map_on fun x hx y hy => (endpoints_match I c b x y hx hy).1
    have hh := (pf c (marks_lt ha) b).nodup_iff.mpr nd'
    exact (List.nodup_map_iff_inj_on nd).mp hh a (marks_own ha) d (by unfold c; rw [eq]; exact marks_own hd) e
  refine ⟨I.degrees,(markers I).map (picked f),I.colours,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have hc := marks_lt ha
    refine ⟨sep.ordered _ hc _ (mem a ha false) _ (mem a ha true),?_,hc⟩
    obtain ⟨d,hd,e⟩ := List.mem_map.mp (mem a ha true)
    change f true a < _
    rw [← e]
    exact end_bound I (in_class I hd).1 _
  · apply (markers_nd I).map_on
    intro a ha d hd e
    exact inj a ha d hd (congrArg (fun x : Edge => x.color) (show picked f a = picked f d from e) : (picked f a).color = (picked f d).color) false (congrArg Edge.left e)
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    intro el er
    exact sep.apart _ (marks_lt ha) _ (marks_lt hd) _ (mem a ha false)
      ((show f false a = f false d from el).symm ▸ mem d hd false)
      _ (mem a ha true) ((show f true a = f true d from er).symm ▸ mem d hd true)
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    intro col
    change a.edge.color = d.edge.color at col
    refine ⟨?_,Nat.ne_of_lt (sep.ordered _ (marks_lt ha) _ (mem a ha false)
      _ (col.symm ▸ mem d hd true))⟩
    intro h
    apply congrArg (picked f)
    exact h.elim (inj a ha d hd col false) (inj a ha d hd col true)

def replacement (f : Bool → Mark → Nat) (a : Mark) : Mark := ⟨picked f a,a.marker⟩

/-- Re-pairing the endpoints does not reassign the marker labels. -/
private theorem same_class (I : Prescription) (sep : Separated I) (f : Bool → Mark → Nat)
    (pf : ∀ c, c < I.colours → ∀ b, ((matchingClass I c).map (f b)).Perm (Side I c b)) (c : Nat) :
    matchingClass (repaired I sep f pf) c = (matchingClass I c).map (replacement f) := by
  have h : markers (repaired I sep f pf) = (markers I).map (replacement f) := by
    apply List.ext_getElem
    · simp [markers,repaired]
    intro i hi hj
    simp [markers,repaired,List.getElem_zipIdx,replacement]
  unfold matchingClass
  rw [h,List.filter_map]
  rfl

theorem same_layer (T : Table) (b : Bool) (g : List Mark) (f : Bool → Mark → Nat)
    (p : (g.map (f b)).Perm (g.map (endpoint b))) :
    layer T ⟨b,g.map (replacement f)⟩ = layer T ⟨b,g⟩ := by
  have l : (selectedLabels T ⟨b,g.map (replacement f)⟩).Perm (selectedLabels T ⟨b,g⟩) := by
    simp only [selectedLabels,List.map_map,List.length_map]
    refine List.Perm.append (List.Perm.append (List.Perm.refl _) ?_) (List.Perm.refl _)
    cases b <;> exact p
  have e : raised T.degrees (selectedLabels T ⟨b,g.map (replacement f)⟩) =
      raised T.degrees (selectedLabels T ⟨b,g⟩) := by
    apply List.map_congr_left
    rintro ⟨d,i⟩ _
    simp only [l.contains_eq]
  simp only [layer,List.length_map,e]

private theorem same_row (I : Prescription) (sep : Separated I) (f : Bool → Mark → Nat)
    (pf : ∀ c, c < I.colours → ∀ b, ((matchingClass I c).map (f b)).Perm (Side I c b)) :
    row (repaired I sep f pf) = row I := by
  let J := repaired I sep f pf
  have h (cs : List Nat) (hc : ∀ c ∈ cs, c < I.colours) (T : Table) :
      (cs.flatMap (fun c => sides c (matchingClass J c))).foldl layer T =
      (cs.flatMap (fun c => sides c (matchingClass I c))).foldl layer T := by
    induction cs generalizing T with
    | nil => rfl
    | cons c cs ih =>
      have le := hc c (by simp)
      have s := same_class I sep f pf c
      have e (T : Table) (b : Bool) :
          layer T ⟨b,matchingClass J c⟩ = layer T ⟨b,matchingClass I c⟩ := by
        unfold J
        rw [s]
        exact same_layer _ _ _ _ (pf c le b)
      simp only [List.flatMap_cons,List.foldl_append]
      rw [ih (fun a ha => hc _ (List.mem_cons_of_mem _ ha))]
      unfold sides
      split <;> simp only [bothSides,List.foldl_cons,List.foldl_nil,e]
  let T := layer (layer (layer ⟨I.degrees,0⟩ full) full) full
  exact congrArg Table.degrees (h (List.range I.colours) (fun _ hc => List.mem_range.mp hc) T)

/-- Any simultaneous choice of the eight matchings suffices.  Choosing the
pairing here is existential and is not part of the numerical algorithm. -/
theorem encode_matches (P : {V : Type} → Map V → Prop)
    (lift : ∀ {V : Type} (M : Map V) (fill : Choice V), P M → P (stack M fill))
    (I : Prescription) (v : BaseValid I) (sep : Separated I) (R : Model I.degrees)
    (prev : P R.map) (h : Matches I R.edge) : ∃ N : Model (row I), P N.map := by
  obtain ⟨f,pf,adj⟩ := functions I h
  let J := repaired I sep f pf
  have jv : BaseValid J := by
    refine ⟨v.1,?_⟩
    simpa [J,repaired,markers] using v.2
  rw [← same_row I sep f pf]
  apply encode_subset P lift J jv R _ (included J) prev
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact adj a ha

theorem stacked (I : Prescription) (v : BaseValid I) (sep : Separated I) (R : Model I.degrees)
    (prev : StackedMap R.map) (h : Matches I R.edge) : ∃ N : Model (row I), StackedMap N.map :=
  encode_matches StackedMap (fun _ fill p => .subdivide p fill) I v sep R prev h

theorem planar_iff (I : Prescription) (v : BaseValid I) (sep : Separated I) :
    SparseBoundary.Planaric (row I) ↔ ∃ R : Model I.degrees, Matches I R.edge := by
  constructor
  · rintro ⟨G,real,hp⟩
    obtain ⟨M,_⟩ := Wagner.tight_embedding _ G (valid I v) real hp
    obtain ⟨S,h,_⟩ := decode I v M
    exact ⟨S,h⟩
  · rintro ⟨S,h⟩
    obtain ⟨M,_⟩ := encode_matches (fun _ => True) (fun _ _ _ => trivial) I v sep S trivial h
    exact ⟨Transfer.graph M,Transfer.graph_realizes M,model_planar M (valid I v)⟩

theorem three_connected (I : Prescription) (v : BaseValid I)
    (h : Promise.ThreeConnectedRow I.degrees) : Promise.ThreeConnectedRow (row I) := by
  have loop {A ts Z} (r : Run A ts Z) (a : Promise.ThreeConnectedRow A.degrees) :
      Promise.ThreeConnectedRow Z.degrees := by
    induction r with
    | nil => exact a
    | @cons T q qs Z hv nd bd _ ih =>
      have len := nd.length_le_of_subset (l₂ := List.range T.degrees.length)
        (fun i hi => List.mem_range.mpr (bd i hi))
      rw [List.length_range,label_count] at len
      exact ih (Promise.layer_three_connected T q hv (valid_layer T q hv nd bd) len a)
  exact loop (run_subset I v _ (included I)) h

end Recognition.RevisionMatching
