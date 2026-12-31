import RevisionDiskPlane

/-! Counts at all occupied labels of the actual sphere graph. -/
namespace Recognition.RevisionDisk.Cycle
open V
variable {b : ℕ} [NeZero b]

abbrev Interior (x : Bits b) := Unit ⊕ ((↥(Finset.Icc 1 b) × ZMod b) ⊕ ↥x)
abbrev Index (x y : Bits b) := ZMod b ⊕ (Interior x ⊕ Interior y)

def point (x : Bits b) : Interior x → V b
| .inl _ => pole
| .inr (.inl (k,i)) => ring k.val i
| .inr (.inr i) => tip i.val

def labelV (x y : Bits b) : Index x y → U b
| .inl i => (false,ring 0 i)
| .inr (.inl a) => (false,point x a)
| .inr (.inr a) => (true,point y a)

omit [NeZero b] in
theorem point_ne (x : Bits b) (a : Interior x) (i : ZMod b) : point x a ≠ ring 0 i := by
  rcases a with u|⟨k,t⟩|t <;> simp [point]
  have := (Finset.mem_Icc.mp k.property).1
  omega

omit [NeZero b] in
theorem point_inj (x : Bits b) : Function.Injective (point x) := by
  rintro (u|⟨k,t⟩|t) (v|⟨l,a⟩|a) <;> simp [point]

omit [NeZero b] in
theorem labelV_inj (x y : Bits b) : Function.Injective (labelV x y) := by
  rintro (u|v|w) (i|j|k) <;>
    simp [labelV,point_ne,Ne.symm (point_ne x _ _),(point_inj x).eq_iff,(point_inj y).eq_iff]

theorem private_pin (s : Bool) (x : Bits b) (a : Interior x) :
    pin s (point x a) = (s,point x a) := by
  simp [pin,point_ne]

def listed (x : Bits b) := (darts x).map Prod.fst

theorem names_eq (x y : Bits b) :
    names x y = (listed x).map (pin false) + (listed y).map (pin true) := by
  unfold names ledger sphere
  rw [Multiset.add_bind,front,back,Multiset.map_add]
  congr 1
  · simp [listed,Multiset.map_map,Function.comp_def,pair]
  · have e : (darts y).map Prod.snd = (darts y).map Prod.fst := by
      rw [←side_sum,Multiset.map_bind,Multiset.map_bind]
      simp [side,add_comm,add_left_comm,add_assoc]
    unfold listed rev
    rw [←e]
    simp [Multiset.map_map,Function.comp_def,pair]

theorem listed_count (x : Bits b) (z : V b) :
    (listed x).count z = mesh x (incidences z) := by
  rw [listed,←side_sum,Multiset.map_bind,Multiset.count_bind,←fold_faces x (incidences z)]
  simp only [side,incidences,hit,Multiset.map_add,Multiset.map_singleton,Multiset.count_add,Multiset.count_singleton]

theorem listed_mem (hb : 5 ≤ b) (x : Bits b) (z : V b) :
    z ∈ listed x ↔ (∃ i, z = ring 0 i) ∨ ∃ a, z = point x a := by
  rw [← Multiset.count_pos,listed_count]
  cases z with
  | pole =>
    rw [pole_corners]
    exact ⟨fun _ => .inr ⟨.inl (),rfl⟩,fun _ => by omega⟩
  | ring k i =>
    rw [ring_corners]
    constructor
    · intro h
      by_cases hk : k = 0
      · exact .inl ⟨i,by rw [hk]⟩
      have hi : k ≤ b := by
        by_contra! he
        simp [hk,he.ne',not_lt_of_ge he.le,not_le_of_gt he,show k ≠ 1 by omega] at h
      exact .inr ⟨.inr (.inl (⟨k,Finset.mem_Icc.mpr ⟨by omega,hi⟩⟩,i)),rfl⟩
    · rintro (⟨j,e⟩|⟨a,e⟩)
      · simp at e; simp [e.1,show 0 < b by omega]
      · rcases a with u|⟨n,t⟩|t <;> simp [point] at e
        have := Finset.mem_Icc.mp n.property
        split_ifs <;> omega
  | tip i =>
    constructor
    · intro hp
      have hi : i ∈ x := by
        by_contra h
        rw [corners] at hp
        simp [hit,h] at hp
      exact .inr ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
    · rintro (⟨j,e⟩|⟨a,e⟩)
      · cases e
      · rcases a with u|⟨n,t⟩|t <;> simp [point] at e
        rw [e,tip_corners x _ t.property]; decide

theorem verts_eq (hb : 5 ≤ b) (x y : Bits b) :
    (verts x y).val = Finset.univ.val.map (labelV x y) := by
  have eq : verts x y = Finset.univ.image (labelV x y) := by
    ext v
    simp only [verts,Multiset.mem_toFinset,names_eq,Multiset.mem_add,Multiset.mem_map,
      listed_mem hb,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro (⟨_,(⟨i,rfl⟩|⟨a,rfl⟩),rfl⟩|⟨_,(⟨i,rfl⟩|⟨a,rfl⟩),rfl⟩)
      · exact ⟨.inl i,by simp [labelV]⟩
      · exact ⟨.inr (.inl a),(private_pin ..).symm⟩
      · exact ⟨.inl i,by simp [labelV]⟩
      · exact ⟨.inr (.inr a),(private_pin ..).symm⟩
    · rintro ⟨(i|a|a),rfl⟩
      · exact .inl ⟨_,.inl ⟨i,rfl⟩,pin_ring _ _⟩
      · exact .inl ⟨_,.inr ⟨a,rfl⟩,private_pin ..⟩
      · exact .inr ⟨_,.inr ⟨a,rfl⟩,private_pin ..⟩
  rw [eq,Finset.image_val,Multiset.dedup_eq_self.mpr (Finset.univ.nodup.map (labelV_inj x y))]

theorem order (hb : 5 ≤ b) (x y : Bits b) :
    (verts x y).card = 2*b^2+b+2+x.card+y.card := by
  rw [←Finset.card_val,verts_eq hb]
  simp [Index,Interior,ZMod.card]
  ring

theorem faces_size (x : Bits b) : (faces x).card = b + 2*b^2 + 2*x.card := by
  rw [← face_count x,←fold_faces x]
  simp [Multiset.map_const',Multiset.sum_replicate]

theorem planar (hb : 5 ≤ b) (x y : Bits b) :
    LeanPool.K5MinorFreeChoosability.IsPlanar (graph hb x y) := by
  apply graph_planar
  · rw [order hb]
    simp [sphere,faces_size]; omega
  · simp [sphere,faces_size]; omega

end Recognition.RevisionDisk.Cycle
