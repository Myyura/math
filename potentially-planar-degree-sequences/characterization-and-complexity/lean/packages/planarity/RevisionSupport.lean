import RevisionShape

/-! The bounded support of the fixed part in equation (common) of §3.4.
Root degrees can grow with B, but they all lie in an interval of constant
length. Small degrees occupy a second, fixed interval. -/
namespace Recognition.RevisionShape
open RevisionBase RevisionMatching Reduction Finset
open RevisionRank (itemCode)

private theorem layer_bound (ts : List Test) (T : Table) (z : Nat) (hz : 3 ≤ z)
    (h : ∀ d ∈ T.degrees, d ≤ z) :
    ∀ d ∈ (ts.foldl layer T).degrees, d ≤ 2^ts.length*z := by
  induction ts generalizing T z with
  | nil => simpa using h
  | cons t ts ih =>
    rw [List.foldl_cons,List.length_cons,pow_succ,mul_assoc]
    apply ih _ _ (by omega)
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨⟨d,i⟩,hd,rfl⟩ := List.mem_map.mp hv
      have u : d ≤ z := h d (List.fst_mem_of_mem_zipIdx hd)
      simp only; omega
    · have := List.eq_of_mem_replicate hv; omega

theorem degree_bound (I : Instance) (h : Valid I) :
    ∀ d ∈ row (inst I h), d ≤ 2^19*(12+4*I.capacity) := by
  rw [← (linear _ (colours I h)).1]
  apply layer_bound _ _ _ (by omega)
  intro d hd
  change d ∈ q I at hd
  simp only [q,List.mem_append,List.mem_map,List.mem_replicate] at hd
  rcases hd with ((((hd|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨w,hw,rfl⟩)|⟨_,rfl⟩
  · have := core_bounds _ h.1 _ hd; omega
  · omega
  · omega
  · omega
  · have := h.2.2.2 w hw; omega
  · exact le_rfl

theorem fixed_support {m B : Nat} {u : List Nat} (hu : Valid ⟨u,m,B⟩) :
    ∃ D : List Nat, D.toFinset.card ≤ 11*2^19 ∧
      ∀ (w : List Nat) (h : Valid ⟨w,m,B⟩),
        (row (inst ⟨w,m,B⟩ h)).Perm (D ++ w.map itemCode) := by
  obtain ⟨r,b,_,large,small,_,p⟩ := common hu
  refine ⟨r++b,?_,p⟩
  let low := Ioc 0 (2^19*10 : Nat)
  let high := Ioc (2^19*(11+4*B)) (2^19*(12+4*B))
  have subset : (r++b).toFinset ⊆ low ∪ high := by
    intro d hd
    have mem := List.mem_toFinset.mp hd
    have out := (p u hu).mem_iff.mpr (List.mem_append_left _ mem)
    have bound : d ≤ 2^19*(12+4*B) := degree_bound _ hu _ out
    have pos := ((valid _ (base_valid _ hu)).2.2 _ out).1
    rcases List.mem_append.mp mem with dR|dB
    · exact mem_union.mpr (.inr (mem_Ioc.mpr ⟨large _ dR,bound⟩))
    · exact mem_union.mpr (.inl (mem_Ioc.mpr ⟨by omega,small _ dB⟩))
  apply ((card_le_card subset).trans (card_union_le _ _)).trans
  rw [show low.card = 2^19*10 by simp [low],show high.card = 2^19 by
    simp only [high,Nat.card_Ioc]
    omega]
  decide

theorem support_bound (I : Instance) (h : Valid I) :
    (row (inst I h)).toFinset.card ≤ 11*2^19 + I.weights.toFinset.card := by
  rcases I with ⟨w,m,B⟩
  obtain ⟨D,n,e⟩ := fixed_support h
  have eq : (row (inst _ h)).toFinset = D.toFinset ∪ w.toFinset.image itemCode := by
    ext x
    simp only [List.mem_toFinset,(e w h).mem_iff,List.mem_append,List.mem_map,mem_union,mem_image]
  rw [eq]
  exact (card_union_le _ _).trans (Nat.add_le_add n card_image_le)

#print axioms fixed_support
#print axioms support_bound
end Recognition.RevisionShape
