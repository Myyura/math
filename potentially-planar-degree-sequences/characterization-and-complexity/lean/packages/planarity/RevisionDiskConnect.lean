import RevisionDiskDarts

/-! Dual connectivity via propagation of a face colouring. -/
namespace Recognition.RevisionDisk.Cycle
open V
variable {b : ℕ} [NeZero b]

def cap (i : ZMod b) : Tri (V b) := (ring b i,ring b (i+1),pole)
def down (k : ℕ) (i : ZMod b) : Tri (V b) := (ring k i,ring k (i+1),ring (k+1) i)
def up (k : ℕ) (i : ZMod b) : Tri (V b) := (ring k (i+1),ring (k+1) (i+1),ring (k+1) i)
def fst (i : ZMod b) : Tri (V b) := (ring 0 i,ring 0 (i+1),tip i)
def snd (i : ZMod b) : Tri (V b) := (ring 0 (i+1),ring 1 i,tip i)
def trd (i : ZMod b) : Tri (V b) := (ring 1 i,ring 0 i,tip i)

theorem mem_faces {x : Bits b} {t} : t ∈ faces x ↔
    (∃ i, cap i = t) ∨
    (∃ k, (1 ≤ k ∧ k < b) ∧ ∃ i, down k i = t ∨ up k i = t) ∨
    (∃ i, ((if i ∈ x then fst i = t ∨ snd i = t ∨ trd i = t else down 0 i = t) ∨
      up 0 i = t)) := by
  simp only [faces,mesh,Multiset.mem_add,Multiset.mem_sum,Finset.mem_univ,true_and,
    Multiset.mem_singleton,Finset.mem_Ico,cell,rest,splitCell,cap,down,up,fst,snd,trd,
    apply_ite (fun s => t ∈ s),or_assoc,eq_comm]

def MonoFaces {α : Type} (S : Multiset (Tri α)) (p : Tri α → Prop) :=
  ∀ t ∈ S, ∀ u ∈ S, ∀ e ∈ side t, e.swap ∈ side u → (p t ↔ p u)

theorem uniform {x : Bits b} {p : Tri (V b) → Prop} (h : MonoFaces (faces x) p) :
    ∀ t ∈ faces x, p t ↔ p (cap 0) := by
  have cm (i : ZMod b) : cap i ∈ faces x := mem_faces.mpr (.inl ⟨i,rfl⟩)
  have dm (k) (lo : 1 ≤ k) (hi : k < b) (i : ZMod b) : down k i ∈ faces x :=
    mem_faces.mpr (.inr (.inl ⟨k,⟨lo,hi⟩,i,.inl rfl⟩))
  have um (k) (lo : 1 ≤ k) (hi : k < b) (i : ZMod b) : up k i ∈ faces x :=
    mem_faces.mpr (.inr (.inl ⟨k,⟨lo,hi⟩,i,.inr rfl⟩))
  have base (i : ZMod b) : p (cap i) ↔ p (cap 0) := by
    suffices ∀ n : ℕ, p (cap (↑n : ZMod b)) ↔ p (cap 0) by simpa using this i.val
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      refine Iff.trans (h _ (cm _) _ (cm (n:ZMod b)) (pole,ring b (↑n+1)) ?_ ?_) ih <;>
        simp [side,cap]
  have belt (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ b) (i : ZMod b) :
      ∃ u ∈ faces x, (ring k i,ring k (i+1)) ∈ side u ∧ (p u ↔ p (cap 0)) := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨_,cm i,by simp [cap,side],base i⟩
    | of_succ k hk ih =>
      obtain ⟨u,hu,e,c⟩ := ih (by omega)
      have a := h _ (um k lo hk i) _ hu (ring (k+1) (i+1),ring (k+1) i) (by simp [side,up]) e
      have d := h _ (dm k lo hk i) _ (um k lo hk i) (ring k (i+1),ring (k+1) i)
        (by simp [side,down]) (by simp [side,up])
      exact ⟨_,dm k lo hk i,by simp [down,side],d.trans (a.trans c)⟩
  have flat (k : ℕ) (hi : k < b) (i : ZMod b) (m : up k i ∈ faces x) :
      p (up k i) ↔ p (cap 0) := by
    obtain ⟨u,hu,e,c⟩ := belt (k+1) (by omega) hi i
    exact (h _ m _ hu (ring (k+1) (i+1),ring (k+1) i) (by simp [side,up]) e).trans c
  intro t ht
  rcases mem_faces.mp ht with ⟨i,rfl⟩|⟨k,⟨lo,hi⟩,i,eq⟩|⟨i,eq⟩
  · exact base i
  · rcases eq with rfl|rfl
    · exact (h _ ht _ (um k lo hi i) (ring k (i+1),ring (k+1) i)
        (by simp [side,down]) (by simp [side,up])).trans (flat _ hi _ (um k lo hi i))
    · exact flat _ hi _ ht
  · have m : up 0 i ∈ faces x := mem_faces.mpr (.inr (.inr ⟨i,.inr rfl⟩))
    have a := flat _ (NeZero.pos b) _ m
    rcases eq with eq|rfl
    · split at eq
      next hi =>
        have ms : snd i ∈ faces x := mem_faces.mpr (.inr (.inr ⟨i,.inl (by simp [hi])⟩))
        have c := (h _ ms _ m (ring 0 (i+1),ring 1 i)
          (by simp [side,snd]) (by simp [side,up])).trans a
        rcases eq with rfl|rfl|rfl
        · exact (h _ ht _ ms (ring 0 (i+1),tip i)
            (by simp [side,fst]) (by simp [side,snd])).trans c
        · exact c
        · exact (h _ ht _ ms (tip i,ring 1 i)
            (by simp [side,trd]) (by simp [side,snd])).trans c
      next =>
        subst t
        exact (h _ ht _ m (ring 0 (i+1),ring 1 i)
          (by simp [side,down]) (by simp [side,up])).trans a
    · exact a

theorem sphere_uniform (x y : Bits b) (p : Tri (U b) → Prop)
    (h : MonoFaces (sphere x y) p) :
    ∀ t ∈ sphere x y, ∀ u ∈ sphere x y, p t ↔ p u := by
  have frontMem (t) (m : t ∈ faces x) : orient false t ∈ sphere x y :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨_,m,rfl⟩))
  have backMem (t) (m : t ∈ faces y) : orient true t ∈ sphere x y :=
    Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨_,m,rfl⟩))
  have pos (s : Bool) (t : Tri (V b)) (e) (m : e ∈ side t) :
      (if s then (pair (pin s) e).swap else pair (pin s) e) ∈ side (orient s t) := by
    simp only [side,Multiset.mem_add,Multiset.mem_singleton,or_assoc] at m
    cases s <;> rcases m with rfl|rfl|rfl <;> simp [side,pair,orient]
  have fr : MonoFaces (faces x) (p ∘ orient false) := by
    intro a ha c hc e m n
    exact h _ (frontMem a ha) _ (frontMem c hc) _ (pos false a e m) (pos false c e.swap n)
  have bk : MonoFaces (faces y) (p ∘ orient true) := by
    intro a ha c hc e m n
    exact h _ (backMem a ha) _ (backMem c hc) _ (pos true a e m) (pos true c e.swap n)
  have rim (z : Bits b) : arc 0 ∈ (faces z).bind side := by
    rw [side_sum,dart_formula]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨0, Finset.mem_val.mpr
      (Finset.mem_univ _),rfl⟩))
  obtain ⟨a,ha,e⟩ := Multiset.mem_bind.mp (rim x)
  obtain ⟨c,hc,g⟩ := Multiset.mem_bind.mp (rim y)
  have bridge := h _ (frontMem a ha) _ (backMem c hc) _ (pos false a _ e)
    (by simpa [arc,pair] using pos true c _ g)
  have all (t) (m : t ∈ sphere x y) : p t ↔ p (orient false a) := by
    simp only [sphere,Multiset.mem_add,Multiset.mem_map] at m
    rcases m with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
    · exact (uniform fr _ hu).trans (uniform fr _ ha).symm
    · exact (uniform bk _ hu).trans ((uniform bk _ hc).symm.trans bridge.symm)
  exact fun t ht u hu => (all t ht).trans (all u hu).symm

end Recognition.RevisionDisk.Cycle
