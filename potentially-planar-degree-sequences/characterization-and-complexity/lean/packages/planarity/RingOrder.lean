import RevisionDiskGraph
import Frontier

/-! Reading the two concentric disks of Proposition 4.4 in one sweep.
The list is a permutation of the actual oriented sphere faces. Here a
vertex is active precisely when incident with a face on each side of the
cut. This file concerns these cuts, independently of queue execution. -/
namespace Recognition.RingOrder
open RevisionDisk.Cycle RevisionDisk.Cycle.V
open PlanarDegrees.Frontier (cost)
variable {b : ℕ} [NeZero b]

/-- The left disk occupies heights -b through 0, the right 0 through b.
The outer stacked tips have height zero. -/
def radius : V b → ℕ
  | pole => b
  | ring k _ => k
  | tip _ => 0

def height (u : U b) : ℤ :=
  if u.1 then radius u.2 else -(radius u.2 : ℤ)

def level (t : Tri (U b)) := min (height t.1) (min (height t.2.1) (height t.2.2))

private theorem height_pin (s : Bool) (v : V b) :
    height (pin s v) = if s then (radius v : ℤ) else -(radius v : ℤ) := by
  cases v <;> cases s <;> simp [height,pin,radius]


/-- Every actual face spans at most one unit of height. -/
private theorem span {x : Bits b} {t : Tri (V b)} (h : t ∈ faces x) (s : Bool) :
    let a := orient s t
    max (height a.1) (max (height a.2.1) (height a.2.2)) ≤ level a + 1 := by
  rcases mem_faces.mp h with ⟨i,rfl⟩ | ⟨k,_,i,rfl|rfl⟩ | ⟨i,eq⟩
  · cases s <;> simp [orient,cap,level,height_pin,radius]
  · cases s <;> simp [orient,down,level,height_pin,radius]
  · cases s <;> simp [orient,up,level,height_pin,radius]
  · split at eq
    · rcases eq with (rfl | rfl | rfl) | rfl <;>
        cases s <;> simp [orient,fst,snd,trd,up,level,height,pin,radius]
    · rcases eq with rfl | rfl <;>
        cases s <;> simp [orient,down,up,level,height,pin,radius]

def corners (t : Tri (U b)) := [t.1,t.2.1,t.2.2]

private theorem corner_range {x y : Bits b} {t : Tri (U b)} (h : t ∈ sphere x y)
    {u} (hu : u ∈ corners t) : level t ≤ height u ∧ height u ≤ level t + 1 := by
  have lim : max (height t.1) (max (height t.2.1) (height t.2.2)) ≤ level t + 1 := by
    rcases Multiset.mem_add.mp h with m | m <;>
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp m
    · exact span ha false
    · exact span ha true
  simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl <;> unfold level at * <;> omega

/-- Sort each disk separately so the whole first disk is a prefix even
when faces on opposite sides have equal height. -/
noncomputable def sweep (s : Bool) (x : Bits b) :=
  ((faces x).map (orient s)).toList.mergeSort (fun a c => level a ≤ level c)

theorem sweep_faces (s : Bool) (x : Bits b) :
    (sweep s x : Multiset _) = (faces x).map (orient s) :=
  (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans (Multiset.coe_toList _)

private theorem sweep_sorted (s : Bool) (x : Bits b) :
    (sweep s x).Pairwise (fun a c => level a ≤ level c) := by
  unfold sweep
  simpa only [decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun a c : Tri (U b) => decide (level a ≤ level c))
      (by intro a c d; simp only [decide_eq_true_eq]; omega)
      (by intro a c; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega)
      ((faces x).map (orient s)).toList

theorem ordered (x y : Bits b) :
    (sweep false x ++ sweep true y).Pairwise (fun a c => level a ≤ level c) := by
  refine List.pairwise_append.mpr ⟨sweep_sorted .., sweep_sorted .., ?_⟩
  intro a ha c hc
  have m : a ∈ (faces x).map (orient false) := by rw [←sweep_faces]; exact ha
  have n : c ∈ (faces y).map (orient true) := by rw [←sweep_faces]; exact hc
  obtain ⟨u,_,rfl⟩ := Multiset.mem_map.mp m
  obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp n
  simp [level,orient,height_pin]
  omega

theorem full (x y : Bits b) :
    ((sweep false x ++ sweep true y : List _) : Multiset _) = sphere x y := by
  rw [← Multiset.coe_add, sweep_faces, sweep_faces]
  rfl

def active (rd todo : List (Tri (U b))) :=
  (rd.flatMap corners).toFinset ∩ (todo.flatMap corners).toFinset

/-- All active vertices lie at two consecutive heights at every cut. -/
theorem two_levels {x y : Bits b} {rd todo : List (Tri (U b))}
    (cut : sweep false x ++ sweep true y = rd ++ todo) :
    ∃ k : ℤ, ∀ u ∈ active rd todo, height u = k ∨ height u = k+1 := by
  by_cases em : rd = []
  · exact ⟨0,by simp [active,em]⟩
  have hw : rd.toFinset.Nonempty := by simpa using em
  obtain ⟨a,ha,hi⟩ := Finset.exists_max_image _ level hw
  have rel := ordered x y
  rw [cut] at rel
  have all := full x y
  rw [cut] at all
  refine ⟨level a,?_⟩
  intro u hu
  obtain ⟨m,n⟩ := Finset.mem_inter.mp hu
  obtain ⟨r,hr,ur⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp m)
  obtain ⟨t,ht,ut⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp n)
  have g := (corner_range (x:=x) (y:=y) (t:=r) (by rw [← all]; exact List.mem_append_left _ hr) ur).2
  have h := (corner_range (x:=x) (y:=y) (t:=t) (by rw [← all]; exact List.mem_append_right _ ht) ut).1
  have := hi r (List.mem_toFinset.mpr hr)
  have := (List.pairwise_append.mp rel).2.2 a (List.mem_toFinset.mp ha) t ht
  omega

private theorem occupied {x y : Bits b} {rd todo : List (Tri (U b))}
    (cut : sweep false x ++ sweep true y = rd ++ todo) :
    active rd todo ⊆ verts x y := by
  intro u hu
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hu).1)
  have m : t ∈ sphere x y := by rw [← full, cut]; exact List.mem_append_left _ ht
  apply Multiset.mem_toFinset.mpr
  apply Multiset.mem_map.mpr
  simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  · exact ⟨(t.1,t.2.1), Multiset.mem_bind.mpr ⟨t,m,by simp [side]⟩, h.symm⟩
  · exact ⟨(t.2.1,t.2.2), Multiset.mem_bind.mpr ⟨t,m,by simp [side]⟩, h.symm⟩
  · exact ⟨(t.2.2,t.1), Multiset.mem_bind.mpr ⟨t,m,by simp [side]⟩, h.symm⟩

private def layer (b : ℕ) [NeZero b] (k : ℤ) : Finset (U b) :=
  (Finset.univ : Bits b).image (fun i => (decide (0 < k), ring k.natAbs i))

private def tips (b : ℕ) [NeZero b] (s : Bool) : Finset (U b) :=
  (Finset.univ : Bits b).image (fun i => (s, tip i))

private def belt (b : ℕ) [NeZero b] (k : ℤ) :=
  layer b k ∪ layer b (k+1) ∪ tips b false ∪ tips b true

private theorem belt_size (k : ℤ) : (belt b k).card ≤ 4*b := by
  have row (l : ℤ) : (layer b l).card ≤ b :=
    Finset.card_image_le.trans (by simp [ZMod.card])
  have t (s : Bool) : (tips b s).card ≤ b :=
    Finset.card_image_le.trans (by simp [ZMod.card])
  unfold belt
  refine (Finset.card_union_le ..).trans ?_
  have := Finset.card_union_le (layer b k ∪ layer b (k+1)) (tips b false)
  have := Finset.card_union_le (layer b k) (layer b (k+1))
  have := row k
  have := row (k+1)
  have := t false
  have := t true
  omega

private theorem cover (hb : 5 ≤ b) (x y : Bits b) {u : U b} (m : u ∈ verts x y)
    {k : ℤ} (h : height u = k ∨ height u = k+1) :
    u ∈ insert (false,pole) (insert (true,pole) (belt b k)) := by
  rw [← Finset.mem_val, verts_eq hb] at m
  obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp m
  have at_height (z : U b) (mz : z ∈ layer b (height z))
      (hz : height z = k ∨ height z = k+1) :
      z ∈ insert (false,pole) (insert (true,pole) (belt b k)) := by
    rcases hz with e | e <;> rw [e] at mz <;> simp [belt,mz]
  rcases a with i | (a | a)
  · exact at_height _ (by simp [labelV,layer,height,radius]) h
  · rcases a with _ | ⟨k,i⟩ | i
    · simp [labelV,point]
    · exact at_height _ (by simp [labelV,layer,height,radius,point]) h
    · simp [labelV,point,belt,tips]
  · rcases a with _ | ⟨k,i⟩ | i
    · simp [labelV,point]
    · have hp : 0 < k.val := (Finset.mem_Icc.mp k.property).1
      exact at_height _ (by simp [labelV,layer,height,radius,point,hp]) h
    · simp [labelV,point,belt,tips]

private theorem inner_bound (hb : 5 ≤ b) (x : Bits b) (a : Interior x) :
    mesh x (incidences (point x a)) ≤ if point x a = pole then b else 10 := by
  rcases a with _ | ⟨k,i⟩ | i
  · simp [point,pole_corners]
  · simp only [point, ring_corners, bit, reduceCtorEq, ite_false]
    split_ifs <;> omega
  · simp [point,tip_corners x _ i.property]

private theorem degree_bound (hb : 5 ≤ b) {x y : Bits b} {u : U b} (m : u ∈ verts x y) :
    (names x y).count u ≤ if u.2 = pole then b else 10 := by
  rw [← Finset.mem_val, verts_eq hb] at m
  obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp m
  rcases a with i | (a | a)
  · simp only [labelV,count_rim,reduceCtorEq,ite_false]
    have p := rim_degree hb x i
    have q := rim_degree hb y i
    simp only [deg, bit] at p q
    split_ifs at p q <;> omega
  · rw [labelV,count_left]; exact inner_bound hb x a
  · rw [labelV,count_right]; exact inner_bound hb y a

theorem active_card (hb : 5 ≤ b) {x y : Bits b} {rd todo : List (Tri (U b))}
    (cut : sweep false x ++ sweep true y = rd ++ todo) :
    (active rd todo).card ≤ 4*b+2 := by
  obtain ⟨k,hk⟩ := two_levels cut
  have sub : active rd todo ⊆ insert (false,pole) (insert (true,pole) (belt b k)) :=
    fun u hu => cover hb x y (occupied cut hu) (hk u hu)
  have := Finset.card_le_card sub
  have := Finset.card_insert_le (false,pole) (insert (true,pole) (belt b k))
  have := Finset.card_insert_le (true,pole) (belt b k)
  have := belt_size (b := b) k
  omega

/-- By RevisionDisk.Cycle.graph_degree the count in names is exactly
the degree in the glued graph. Any partial red degree bounded by this
value can be charged here, including when both poles are counted. -/
theorem counter_bound (hb : 5 ≤ b) {x y : Bits b} {rd todo : List (Tri (U b))}
    (cut : sweep false x ++ sweep true y = rd ++ todo)
    (d : U b → ℕ) (bound : ∀ u ∈ active rd todo, d u ≤ (names x y).count u) :
    ∑ u ∈ active rd todo, cost (d u) ≤ 55*b := by
  have each : ∀ u ∈ active rd todo, cost (d u) ≤
      12 + (if (false,pole) = u then b else 0) + (if (true,pole) = u then b else 0) := by
    intro u hu
    have h := (bound u hu).trans (degree_bound hb (occupied cut hu))
    have lo := Nat.log2_le_self (d u + 1)
    unfold cost
    rcases u with ⟨s,v⟩
    cases s <;> cases v <;> simp at h ⊢ <;> omega
  have sum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_ite_eq] at sum
  have := active_card hb cut
  split_ifs at sum <;> omega

/-- The cut after the first disk is present. All prefixes of the same
ordered sphere have O(b) active vertices and O(b) counter bits. -/
theorem ring_order (hb : 5 ≤ b) (x y : Bits b) :
    ∃ left right : List (Tri (U b)),
      (left : Multiset _) = (faces x).map (orient false) ∧
      (right : Multiset _) = (faces y).map (orient true) ∧
      ((left ++ right : List _) : Multiset _) = sphere x y ∧
      (left ++ right).Pairwise (fun a c => level a ≤ level c) ∧
      ∀ rd todo, left ++ right = rd ++ todo →
        (∃ k : ℤ, ∀ u ∈ active rd todo, height u = k ∨ height u = k+1) ∧
        (active rd todo).card ≤ 4*b+2 ∧
        ∀ d : U b → ℕ, (∀ u ∈ active rd todo, d u ≤ (names x y).count u) →
          ∑ u ∈ active rd todo, cost (d u) ≤ 55*b :=
  ⟨sweep false x, sweep true y, sweep_faces .., sweep_faces .., full x y,
    ordered x y, fun _ _ cut => ⟨two_levels cut, active_card hb cut, counter_bound hb cut⟩⟩

end Recognition.RingOrder
