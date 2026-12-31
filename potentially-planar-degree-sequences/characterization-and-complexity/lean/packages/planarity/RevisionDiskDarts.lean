import RevisionDiskMesh
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
Directed edge census of a concentric disk. Each private edge has exactly
two opposite darts. Boundary edges occur once, in cyclic order.
-/
namespace Recognition.RevisionDisk.Cycle
open V
variable {b : ℕ} [NeZero b]

abbrev Edge (x : Bits b) :=
  ZMod b ⊕ ((Fin b × ZMod b × Fin 3) ⊕ (↥x × Fin 3))

def ends (x : Bits b) : Edge x → V b × V b
  | .inl i => (ring b i,pole)
  | .inr (.inl (k,i,j)) =>
    ![(ring (k.val+1) i,ring (k.val+1) (i+1)),
      (ring k.val i,ring (k.val+1) i),
      (ring k.val (i+1),ring (k.val+1) i)] j
  | .inr (.inr (i,j)) => (tip i.val,![ring 0 i.val,ring 0 (i.val+1),ring 1 i.val] j)

def arc (i : ZMod b) : V b × V b := (ring 0 i,ring 0 (i+1))
def rimD (b : ℕ) [NeZero b] := (Finset.univ : Bits b).val.map arc
def innerD (x : Bits b) := (Finset.univ : Finset (Edge x)).val.map (ends x)
def rev {α : Type} (s : Multiset (α × α)) := s.map Prod.swap
def darts (x : Bits b) := mesh x (fun u v w =>
    ({(u,v)} : Multiset _) + {(v,w)} + {(w,u)})

variable {M : Type} [AddCommMonoid M]

def edgeSum (f : V b → V b → M) (u v w : V b) := f u v + f v w + f w u
def double (f : V b → V b → M) (u v : V b) := f u v + f v u

theorem fold_darts (x : Bits b) (f : V b → V b → M) :
    mesh x (edgeSum f) =
      (∑ i, f (ring 0 i) (ring 0 (i+1))) +
      ∑ e : Edge x, double f (ends x e).1 (ends x e).2 := by
  let g (i : ZMod b) := double f (tip i) (ring 0 i) + double f (tip i) (ring 0 (i+1)) +
    double f (tip i) (ring 1 i)
  let row (k : ℕ) := ∑ i : ZMod b, f (ring k i) (ring k (i+1))
  let belt (k : ℕ) := ∑ i : ZMod b, (double f (ring (k+1) i) (ring (k+1) (i+1)) +
    double f (ring k i) (ring (k+1) i) + double f (ring k (i+1)) (ring (k+1) i))
  have shift (u : ZMod b → M) : (∑ i, u (i+1)) = ∑ i, u i :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  have bands (n : ℕ) :
      row n + (∑ k ∈ Finset.range n, ∑ i : ZMod b,
        (cell (edgeSum f) k i + rest (edgeSum f) k i)) =
      row 0 + ∑ k ∈ Finset.range n, belt k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,←add_assoc (row 0),←ih]
      simp only [cell,rest,edgeSum,Finset.sum_add_distrib,belt,double,row,
        shift (fun i => f (ring n i) (ring (n+1) i))]
      ac_rfl
  rw [expand x _ g (by intro i; unfold g cell splitCell edgeSum double; ac_rfl)]
  have cone : (∑ i : ZMod b, edgeSum f (ring b i) (ring b (i+1)) pole) =
      row b + ∑ i : ZMod b, double f (ring b i) pole := by
    simp only [edgeSum,double,row,Finset.sum_add_distrib,
      shift (fun i => f (ring b i) pole)]
    ac_rfl
  rw [cone,add_right_comm (row b), bands, Fintype.sum_sum_type,Fintype.sum_sum_type,
      Fintype.sum_prod_type,Fintype.sum_prod_type]
  have be : (∑ k : Fin b, ∑ ij : ZMod b × Fin 3,
      double f (ends x (.inr (.inl (k,ij)))).1 (ends x (.inr (.inl (k,ij)))).2) =
      ∑ k ∈ Finset.range b, belt k := by
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_succ,ends,belt,add_assoc]
  rw [be]
  have sp : (∑ i : ↥x, ∑ j : Fin 3,
      double f (ends x (.inr (.inr (i,j)))).1 (ends x (.inr (.inr (i,j)))).2) =
      ∑ i ∈ x, g i := by
    rw [← Finset.attach_eq_univ,← Finset.sum_attach x]
    apply Finset.sum_congr rfl
    intro i _
    simp [Fin.sum_univ_succ,ends,g,add_assoc]
  rw [sp]
  simp only [row,ends]
  ac_rfl

theorem dart_formula (x : Bits b) : darts x = rimD b + (innerD x + rev (innerD x)) := by
  have h := fold_darts x (fun u v => ({(u,v)} : Multiset _))
  have sumOne {ι α : Type} [Fintype ι] (f : ι → α) :
      (∑ i : ι, ({f i} : Multiset α)) = Finset.univ.val.map f := by
    rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (Multiset.map f _),
      Multiset.map_map]
    rfl
  unfold darts rimD innerD rev
  rw [Multiset.map_map]
  refine h.trans ?_
  simp only [double,Finset.sum_add_distrib,sumOne]
  rfl

omit [NeZero b] in
theorem plus_one (hb : 5 ≤ b) (i : ZMod b) : i+1 ≠ i := by
  intro h
  have e : (1 : ZMod b)=0 := add_left_cancel (h.trans (add_zero i).symm)
  have a := congrArg ZMod.val e
  have : b ≠ 1 := by omega
  simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < b by omega)] at a

omit [NeZero b] in
theorem plus_two (hb : 5 ≤ b) (i : ZMod b) : i+1+1 ≠ i := by
  intro h
  rw [add_assoc] at h
  have e : ((2:ℕ) : ZMod b)=0 := by
    rw [Nat.cast_ofNat,←one_add_one_eq_two]
    exact add_left_cancel (h.trans (add_zero i).symm)
  have a := congrArg ZMod.val e
  rw [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt (show 2 < b by omega)] at a; omega

theorem ends_inj (hb : 5 ≤ b) (x : Bits b) : Function.Injective (ends x) := by
  intro a c
  have ne := plus_one hb
  rcases a with i|⟨k,i,j⟩|⟨i,j⟩ <;> rcases c with t|⟨n,t,l⟩|⟨t,l⟩ <;>
    (try fin_cases j) <;> (try fin_cases l) <;>
    simp [ends] <;> grind

omit [NeZero b] in
theorem arc_inj : Function.Injective (arc (b:=b)) := by
  intro i j h; simpa [arc] using h

theorem no_back (hb : 5 ≤ b) (x : Bits b) (a c : Edge x) :
    ends x a ≠ (ends x c).swap := by
  have ne := plus_one hb
  have no := plus_two hb
  rcases a with i|⟨k,i,j⟩|⟨i,j⟩ <;> rcases c with t|⟨n,t,l⟩|⟨t,l⟩ <;>
    (try fin_cases j) <;> (try fin_cases l) <;>
    simp [ends] <;> grind

theorem inner_away (x : Bits b) (a : Edge x) (i j : ZMod b) :
    ends x a ≠ (ring 0 i, ring 0 j) := by
  rcases a with i|⟨k,i,j⟩|⟨i,j⟩ <;> (try fin_cases j) <;> simp [ends]

def coreD (x : Bits b) := innerD x + rev (innerD x)
theorem core_away (x : Bits b) (i j : ZMod b) :
    (ring 0 i,ring 0 j) ∉ coreD x := by
  simp only [coreD,innerD,rev,Multiset.mem_add,Multiset.mem_map]
  rintro (⟨a,_,e⟩|⟨u,⟨a,_,rfl⟩,e⟩)
  · exact inner_away x a i j e
  · exact inner_away x a j i (congrArg Prod.swap e)

theorem core_nd (hb : 5 ≤ b) (x : Bits b) : (coreD x).Nodup := by
  have nd := Multiset.Nodup.map (ends_inj hb x) (Finset.univ.nodup)
  refine Multiset.nodup_add.mpr ⟨nd,nd.map (fun _ _ h => Prod.swap_injective h),?_⟩
  rw [Multiset.disjoint_left]
  simp only [innerD,rev,Multiset.mem_map]
  rintro z ⟨a,_,rfl⟩ ⟨w,⟨c,_,rfl⟩,eq⟩
  exact no_back hb x a c eq.symm

theorem dart_ne (hb : 5 ≤ b) (x : Bits b) (e : V b × V b) (he : e ∈ darts x) :
    e.1 ≠ e.2 := by
  rw [dart_formula] at he
  simp only [rimD,innerD,rev,Multiset.mem_add,Multiset.mem_map] at he
  have guard (a : Edge x) : (ends x a).1 ≠ (ends x a).2 := by
    intro eq
    exact no_back hb x a a (Prod.ext eq eq.symm)
  rcases he with ⟨i,_,rfl⟩|⟨a,_,rfl⟩|⟨u,⟨a,_,rfl⟩,rfl⟩
  · simp [arc,Ne.symm (plus_one hb i)]
  · exact guard a
  · exact (guard a).symm

abbrev U (b : ℕ) := Bool × V b

def pin (s : Bool) (z : V b) : U b := (if ∃ i, z = ring 0 i then false else s,z)

theorem pin_inj (s : Bool) : Function.Injective (pin (b:=b) s) :=
  fun _ _ h => congrArg Prod.snd h

@[simp] theorem pin_ring (s : Bool) (i : ZMod b) : pin s (ring 0 i) = (false, ring 0 i) := by
  simp [pin]

def pair {α β : Type} (f : α → β) (e : α × α) := (f e.1, f e.2)
def halfD (s : Bool) (x : Bits b) := (coreD x).map (pair (pin s))
def beltD (b : ℕ) [NeZero b] := (rimD b).map (pair (pin false))

def wholeD (x y : Bits b) :=
   beltD b + rev (beltD b) + halfD false x + halfD true y

theorem pin_pair_inj (s : Bool) : Function.Injective (pair (pin (b:=b) s)) :=
  fun _ _ h => Prod.ext (pin_inj s (Prod.mk.inj h).1) (pin_inj s (Prod.mk.inj h).2)

theorem half_away (x : Bits b) (s : Bool) (i j : ZMod b) :
    ((false,ring 0 i),(false,ring 0 j)) ∉ halfD s x := by
  intro h
  obtain ⟨e,h,e'⟩ := Multiset.mem_map.mp h
  have eq : e = (ring 0 i,ring 0 j) := by
    apply pin_pair_inj s
    simpa [pair] using e'
  exact core_away x i j (eq ▸ h)

theorem whole_nd (hb : 5 ≤ b) (x y : Bits b) : (wholeD x y).Nodup := by
  have nd : (beltD b).Nodup :=
    (Finset.univ.nodup.map arc_inj).map (pin_pair_inj false)
  have dn (s : Bool) (z : Bits b) : (halfD s z).Nodup := (core_nd hb z).map (pin_pair_inj s)
  have away (s : Bool) (z : Bits b) : Disjoint (beltD b + rev (beltD b)) (halfD s z) := by
    rw [Multiset.disjoint_left]
    simp only [beltD,rimD,rev,Multiset.mem_map,Multiset.mem_add]
    rintro e (⟨_,⟨i,_,rfl⟩,rfl⟩|⟨_,⟨_,⟨i,_,rfl⟩,rfl⟩,rfl⟩) <;>
      simp [arc,pair,half_away]
  have bd : Disjoint (beltD b) (rev (beltD b)) := by
    rw [Multiset.disjoint_left]
    simp only [beltD,rimD,rev,Multiset.mem_map]
    rintro e ⟨_,⟨i,_,rfl⟩,rfl⟩ ⟨_,⟨_,⟨j,_,rfl⟩,rfl⟩,eq⟩
    simp [arc,pair] at eq
    exact plus_two hb j (by rw [eq.1,←eq.2])
  have both : (beltD b + rev (beltD b)).Nodup :=
    Multiset.nodup_add.mpr ⟨nd,nd.map Prod.swap_injective,bd⟩
  refine Multiset.nodup_add.mpr ⟨Multiset.nodup_add.mpr ⟨both,dn _ _,away _ _⟩,dn _ _,?_⟩
  rw [Multiset.disjoint_left]
  intro e m n
  rcases Multiset.mem_add.mp m with m|m
  · exact Multiset.disjoint_left.mp (away _ _) m n
  obtain ⟨⟨u,v⟩,h,rfl⟩ := Multiset.mem_map.mp n
  obtain ⟨⟨a,c⟩,_,eq⟩ := Multiset.mem_map.mp m
  simp [pair,pin] at eq
  obtain ⟨⟨⟨i,rfl⟩,_⟩,⟨⟨j,rfl⟩,_⟩⟩ := eq
  exact core_away y i j h

abbrev Tri (α : Type) := α × α × α

def side {α : Type} (t : Tri α) : Multiset (α × α) :=
  {(t.1,t.2.1)} + {(t.2.1,t.2.2)} + {(t.2.2,t.1)}

def orient (s : Bool) (t : Tri (V b)) : Tri (U b) :=
  if s then (pin s t.1,pin s t.2.2,pin s t.2.1) else
    (pin s t.1,pin s t.2.1,pin s t.2.2)

def sphere (x y : Bits b) := (faces x).map (orient false) + (faces y).map (orient true)

theorem side_sum (x : Bits b) : (faces x).bind side = darts x := by
  rw [Multiset.bind]
  exact fold_faces x (fun u v w => side (u,v,w))

theorem swap_half (x : Bits b) : rev (halfD true x) = halfD true x := by
  simp only [rev,halfD,coreD,Multiset.map_add,Multiset.map_map]
  exact add_comm _ _

theorem front (x : Bits b) : ((faces x).map (orient false)).bind side =
      (darts x).map (pair (pin false)) := by
    rw [←side_sum,Multiset.bind_map,Multiset.map_bind]
    simp [side,orient,pair]

theorem back (y : Bits b) : ((faces y).map (orient true)).bind side =
      rev ((darts y).map (pair (pin true))) := by
    rw [←side_sum,rev,Multiset.bind_map,Multiset.map_bind,Multiset.map_bind]
    simp [side,orient,pair,add_comm,add_left_comm,add_assoc]

theorem sphere_darts (x y : Bits b) : (sphere x y).bind side = wholeD x y := by
  have rim : (rimD b).map (pair (pin true)) = beltD b := by
    simp [beltD,rimD,Multiset.map_map,Function.comp_def,pair,arc]
  rw [sphere,Multiset.add_bind,front,back,dart_formula,dart_formula,Multiset.map_add,Multiset.map_add (pair (pin true)),rim]
  change beltD b + halfD false x + rev (beltD b + halfD true y) = _
  rw [show rev (beltD b + halfD true y) = rev (beltD b) + rev (halfD true y)
    from Multiset.map_add ..,swap_half,wholeD]
  ac_rfl

theorem sphere_ne (hb : 5 ≤ b) (x y : Bits b) {e} (he : e ∈ (sphere x y).bind side) :
    e.1 ≠ e.2 := by
  rw [sphere,Multiset.add_bind,front,back] at he
  simp only [rev,Multiset.mem_map,Multiset.mem_add] at he
  rcases he with ⟨a,h,rfl⟩|⟨_,⟨a,h,rfl⟩,rfl⟩
  · exact (pin_inj false).ne (dart_ne hb x a h)
  · exact (pin_inj true).ne (dart_ne hb y a h).symm

theorem sphere_twin (x y : Bits b) {e} (he : e ∈ (sphere x y).bind side) :
    e.swap ∈ (sphere x y).bind side := by
  have both (s : Bool) (z : Bits b) : rev (halfD s z) = halfD s z := by
    simp only [rev,halfD,coreD,Multiset.map_add,Multiset.map_map]
    exact add_comm _ _
  have e' : rev (wholeD x y) = wholeD x y := by
    have radd (p q : Multiset (U b × U b)) : rev (p+q) = rev p + rev q :=
      Multiset.map_add ..
    rw [wholeD,radd,radd,radd,both,both]
    simp [rev,Multiset.map_map,add_comm]
  rw [sphere_darts] at he ⊢
  rw [←e']
  exact Multiset.mem_map.mpr ⟨_,he,rfl⟩

end Recognition.RevisionDisk.Cycle
