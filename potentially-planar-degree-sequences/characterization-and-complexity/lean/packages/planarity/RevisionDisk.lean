import RevisionDiskBounds
import RevisionDiskAlign

/-!
New disk constructions in the recognition and complexity manuscript.
The triangular statement uses StackedQuota, StackedHistory and StackedTable.
The cyclic statement starts from the explicit triangle fold in RevisionDiskMesh.
RevisionDiskDarts and RevisionDiskConnect certify a simple closed dart table
with connected dual. RevisionDiskPlane and RevisionDiskVertices reconstruct
its simple graph and plane rotation. RevisionDiskGraph and RevisionDiskAlign
compute the degrees and transport every boundary identification.
-/

namespace Recognition.RevisionDisk.Cycle
open V
variable {b : ℕ} [NeZero b]

def target (b : ℕ) :=
  profile b (b/2) + profile b (b-b/2) + Multiset.replicate b 8

def rim (x : Bits b) (i : ZMod b) := mesh x (incidences (ring 0 i)) + 1

def joined (x y : Bits b) (t : Turn b) :=
  inside x + inside y + (Finset.univ : Bits b).val.map
    (fun i => rim x i + rim y (vertex t i) - 2)

theorem compatible (hb : 5 ≤ b) (odd : Odd b) (x y : Bits b)
    (hx : x.card = b/2) (hy : y.card = b/2) :
    (∃ t, joined x yᶜ t = target b) ↔ x ∈ orbit y := by
  simp only [joined,target,inside_eq hb,Finset.card_compl,ZMod.card,hx,hy,
    add_right_inj,Multiset.eq_replicate,Multiset.card_map,Finset.card_val,
    Finset.card_univ,true_and,rim,rim_degree hb]
  constructor
  · rintro ⟨t,h⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,((match_iff odd x y t).mp ?_).symm⟩
    intro i
    exact h _ (Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩)
  · intro h
    obtain ⟨t,_,e⟩ := Finset.mem_image.mp h
    refine ⟨t,?_⟩
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact (match_iff odd x y t).mpr e.symm i

theorem profile_card (b h : ℕ) (hh : h ≤ b) (hb : 5 ≤ b) :
    (profile b h).card = b^2+1+h := by
  simp [profile,Multiset.card_nsmul]
  have e : (b-2)*b + 2*b = b^2 := by rw [←add_mul,Nat.sub_add_cancel (by omega),pow_two]
  omega

omit [NeZero b] in
theorem target_card (hb : 5 ≤ b) : (target b).card = 2*b^2 + 2*b + 2 := by
  rw [target,Multiset.card_add,Multiset.card_add,Multiset.card_replicate,
    profile_card _ _ (by omega) hb,profile_card _ _ (by omega) hb]
  omega

theorem family (hb : 5 ≤ b) (odd : Odd b) :
    ∃ S : Finset (Bits b), b.choose (b/2) ≤ 2*b*S.card ∧
      (∀ x ∈ S, inside x = profile b (b/2) ∧
       inside xᶜ = profile b (b-b/2) ∧
       mesh x (fun _ _ _ => 1) = b + 2*b^2 + 2*(b/2)) ∧
      ∀ x ∈ S, ∀ y ∈ S, (∃ t, joined x yᶜ t = target b) ↔ x = y := by
  obtain ⟨S,hc,hx,he⟩ := many b
  refine ⟨S,hc,fun x h => ?_,fun x h y g => ?_⟩
  · simp [inside_eq hb,Finset.card_compl,ZMod.card,hx x h,face_count]
  · rw [compatible hb odd _ _ (hx x h) (hx y g)]
    exact ⟨he x h y g,by rintro rfl; exact self_mem _⟩

theorem exponential {t b : ℕ} [NeZero b] (ht : 10 ≤ t) (e : b = 2*t+1) :
    t ≤ (target b).card ∧ ∃ S : Finset (Bits b),
      2^((target b).card.sqrt/4) ≤ S.card ∧
      (∀ x ∈ S, inside x = profile b (b/2)) ∧
      ∀ x ∈ S, ∀ y ∈ S, (∃ s, joined x yᶜ s = target b) ↔ x = y := by
  have hb : 5 ≤ b := by omega
  obtain ⟨S,hc,hx,he⟩ := family hb ⟨t,e⟩
  rw [target_card hb]
  refine ⟨by omega,S,?_,fun x h => (hx x h).1,he⟩
  have hc' : 2^t ≤ S.card := lower ht (by rw [←e]; exact hc)
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hc'
  have h := Nat.sqrt_le (2*b^2+2*b+2)
  have hs : (2*b^2+2*b+2).sqrt ≤ 4*t := by
    subst b; nlinarith
  omega
open LeanPool.K5MinorFreeChoosability

/-- An arbitrary cycle identification can be used. The graph has
exactly the edges from the two disks (aligned_edges), with precisely
the indicated seam labels identified (seam_iff). -/
def Compatible (hb : 5 ≤ b) (x y : Bits b) :=
  ∃ t, IsPlanar (graph hb x (act y t)) ∧ degrees hb x (act y t) = target b

theorem graph_joined (hb : 5 ≤ b) (x y : Bits b) (t : Turn b) :
    degrees hb x (act y t) = joined x y t := by
  rw [degrees_eq,joined,inside_eq hb (act y t),act_card,inside_eq hb y]
  simp only [rim,rim_degree hb,aligned]

theorem graph_match (hb : 5 ≤ b) (odd : Odd b) (x y : Bits b)
    (hx : x.card = b/2) (hy : y.card = b/2) :
    Compatible hb x yᶜ ↔ x ∈ orbit y := by
  rw [←compatible hb odd x y hx hy]
  simp only [Compatible,planar,true_and,graph_joined]

theorem graph_family (hb : 5 ≤ b) (odd : Odd b) :
    ∃ S : Finset (Bits b), b.choose (b/2) ≤ 2*b*S.card ∧
      (∀ x ∈ S, inside x = profile b (b/2) ∧
       inside xᶜ = profile b (b-b/2) ∧
       (faces x).card = b + 2*b^2 + 2*(b/2)) ∧
      ∀ x ∈ S, ∀ y ∈ S, Compatible hb x yᶜ ↔ x = y := by
  obtain ⟨S,hc,hx,he⟩ := many b
  refine ⟨S,hc,fun x h => ?_,fun x h y g => ?_⟩
  · simp [inside_eq hb,Finset.card_compl,ZMod.card,hx x h,faces_size]
  · rw [graph_match hb odd _ _ (hx x h) (hx y g)]
    exact ⟨he x h y g,by rintro rfl; exact self_mem _⟩

theorem graph_exponential {t b : ℕ} [NeZero b] (ht : 10 ≤ t) (e : b = 2*t+1) :
    t ≤ (target b).card ∧ ∃ S : Finset (Bits b),
      2^((target b).card.sqrt/4) ≤ S.card ∧
      (∀ x ∈ S, inside x = profile b (b/2)) ∧
      ∀ x ∈ S, ∀ y ∈ S, Compatible (by omega) x yᶜ ↔ x = y := by
  obtain ⟨u,S,hc,hx,he⟩ := exponential ht e
  refine ⟨u,S,hc,hx,fun x h y g => ?_⟩
  rw [← he x h y g]
  simp only [Compatible,planar,true_and,graph_joined]


/-- At the cut directly after reading the first disk, keep the sides
whose twins have not yet appeared. The result is a multiset, so the
identity below also certifies that no boundary edge was repeated. -/
def pending (x : Bits b) :=
  let read := ((faces x).map (orient false)).bind side
  read.filter (fun e => e.swap ∉ read)

theorem pending_eq (hb : 5 ≤ b) (x : Bits b) : pending x = beltD b := by
  have read : ((faces x).map (orient false)).bind side = beltD b + halfD false x := by
    rw [front,dart_formula,Multiset.map_add]
    rfl
  have dis : Disjoint (beltD b) (rev (beltD b)) :=
    (Multiset.nodup_add.mp (Multiset.nodup_add.mp
      (Multiset.nodup_add.mp (whole_nd hb x x)).1).1).2.2
  have no (e) (m : e ∈ beltD b) : e.swap ∉ beltD b + halfD false x := by
    intro h
    rcases Multiset.mem_add.mp h with u|u
    · exact Multiset.disjoint_left.mp dis m (Multiset.mem_map.mpr ⟨_,u,rfl⟩)
    · obtain ⟨_,g,rfl⟩ := Multiset.mem_map.mp m
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp g
      simp [pair,arc,half_away] at u
  have yes (e) (m : e ∈ halfD false x) : e.swap ∈ beltD b + halfD false x := by
    apply Multiset.mem_add.mpr
    right
    have r : rev (halfD false x) = halfD false x := by
      simp only [rev,halfD,coreD,Multiset.map_add,Multiset.map_map]
      exact add_comm _ _
    rw [←r]
    exact Multiset.mem_map.mpr ⟨e,m,rfl⟩
  unfold pending
  rw [read]; dsimp only
  rw [Multiset.filter_add,Multiset.filter_eq_self.mpr no,
    Multiset.filter_eq_nil.mpr (fun e h => not_not.mpr (yes e h)),add_zero]

/-- A summary that answers the specified completion queries must have
at least this many values. No assumption is made on how it is computed.
The conclusion is restricted to summaries preserving these queries. -/
theorem states_lower {t : ℕ} (ht : 10 ≤ t) (e : b = 2*t+1) {K : Type} [Fintype K]
    (save : Bits b → K) (ask : K → Bits b → Prop)
    (correct : ∀ x y, inside x = profile b (b/2) →
      (ask (save x) y ↔ Compatible (by omega) x y)) :
    2^((target b).card.sqrt/4) ≤ Fintype.card K := by
  classical
  obtain ⟨_,S,sz,hx,eq⟩ := graph_exponential ht e
  have inj : Set.InjOn save ↑S := by
    intro x ux y uy same
    apply (eq x ux y uy).mp
    rw [←correct _ _ (hx _ ux),same,correct _ _ (hx _ uy)]
    exact (eq y uy y uy).mpr rfl
  exact sz.trans ((Finset.card_image_of_injOn inj) ▸ Finset.card_le_univ (S.image save))

end Recognition.RevisionDisk.Cycle

namespace Recognition.RevisionDisk

/-- The analogous query-preserving bound for a fixed triangular border. -/
theorem stacked_states {p r : ℕ} {K : Type} [Fintype K]
    (save : Word p r → K) (ask : K → Word p r → Prop)
    (correct : ∀ w v, ask (save w) (bar v) ↔
      ∃ U : Multiset ℕ, U.card = 3 ∧ U + profile (bar v) + profile w = target p r) :
    (r+1)^p ≤ Fintype.card K := by
  have inj : Function.Injective save := by
    intro w v same
    rw [←compatible_iff,←correct,same,correct,compatible_iff]
  simpa [Word,Fintype.card_fun] using Fintype.card_le_of_injective save inj

end Recognition.RevisionDisk


open Recognition.RevisionDisk
#print axioms compatible_iff
#print axioms target_stacked
#print axioms table_lower
#print axioms table_exponent
#print axioms sqrt_lower
#print axioms Cycle.fold_faces
#print axioms Cycle.family
#print axioms Cycle.exponential
#print axioms Cycle.all_turns
#print axioms Cycle.aligned_edges
#print axioms Cycle.turn_auto
#print axioms Cycle.seam_iff
#print axioms Cycle.planar
#print axioms Cycle.degrees_eq
#print axioms Cycle.graph_family
#print axioms Cycle.graph_exponential
#print axioms Cycle.pending_eq
#print axioms Cycle.states_lower
#print axioms stacked_states
