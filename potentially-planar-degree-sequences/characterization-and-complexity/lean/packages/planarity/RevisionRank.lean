import RevisionRankMatrix

/-! Corollary 3.4. An explicit diagonal submatrix survives even when products
are required to agree with K only on sorted, graphic inputs of the prescribed
sum. No lower bound for unrestricted recognition algorithms is asserted. -/
namespace Recognition.RevisionRank
open Reduction SparseBoundary

variable {n a r : ℕ}

def Pattern (u : Fin r → Block n a) (v : Fin r → Block n (n-a)) : Prop :=
  ∀ i j, let d := (u i).val ++ (v j).val
         Good d ∧ (Planaric d ↔ i=j)

theorem Pattern.length {u : Fin r → Block n a} {v : Fin r → Block n (n-a)}
    (_p : Pattern u v) (ha : a ≤ n) (i j : Fin r) :
    ((u i).val ++ (v j).val).length = n := by
  rw [List.length_append,(blocks_spec.mp (u i).property).1,(blocks_spec.mp (v j).property).1]
  omega

theorem Pattern.injective {u : Fin r → Block n a} {v : Fin r → Block n (n-a)}
    (p : Pattern u v) : Function.Injective u ∧ Function.Injective v := by
  constructor
  · intro i j h
    apply (p i j).2.mp
    rw [h]
    exact (p j j).2.mpr rfl
  · intro i j h
    apply (p i j).2.mp
    rw [←h]
    exact (p i i).2.mpr rfl

theorem Pattern.coefficients {u : Fin r → Block n a} {v : Fin r → Block n (n-a)}
    (p : Pattern u v) (ha : a ≤ n) (i j : Fin r) :
    let c := (facePolynomial ((u i).val ++ (v j).val)).coeff (2*n-4)
    (0 < c ↔ i=j) ∧ (c=0 ↔ i≠j) := by
  have pos := (coefficient_pos_iff (p i j).1.2.1).trans (p i j).2
  rw [p.length ha] at pos
  refine ⟨pos,?_⟩
  unfold Ne
  rw [←not_iff_not.mpr pos]
  have := coefficient_nonneg ((u i).val ++ (v j).val) (2*n-4)
  omega

variable (F : Type*) [Field F] [CharZero F]

theorem Pattern.rank {u : Fin r → Block n a} {v : Fin r → Block n (n-a)}
    (p : Pattern u v) (ha : a ≤ n) :
    ((K F n a).submatrix u v).rank = r := by
  refine Eq.trans ?_ (Fintype.card_fin r)
  apply rank_equality
  intro i j
  exact (entry_ne_zero F (p.length ha i j) (p i j).1).trans (p i j).2

/-- The output has order at least k² already from its item degrees. -/
private theorem order_lower {k c : ℕ} {s : Finset ℕ} {roots bg : List ℕ}
    (hk : 0 < k) (hr : roots.length=k) (hs : s ∈ subsetClass k c)
    (h : Good (left k roots s ++ right k bg s)) :
    k*k ≤ bg.length + 4*k := by
  have valid := items_valid hk hs hs
  have len : (items k s s).length = 3*k := valid.2.1
  have low (x) (hx : x ∈ (items k s s).map itemCode) : 2*k ≤ x := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    have : 52*k < 4*w := (valid.2.2.2 _ hw).1
    unfold itemCode
    omega
  have lb := ((items k s s).map itemCode).length_nsmul_le_sum _ low
  rw [List.length_map,len,smul_eq_mul] at lb
  have mass := h.2.1.2.1
  rw [block_perm.sum_eq,block_perm.length_eq,List.sum_append,List.length_append,
    List.length_append,List.length_map,len,hr] at mass
  nlinarith [Nat.zero_le (roots ++ bg).sum]

/-- The k-dependent witness, including both quadratic size bounds. -/
theorem rank_family (red : ReductionFamily) {k : ℕ} (hk : 12 ≤ k) :
    ∃ n r : ℕ, 3*k < n ∧ k*k ≤ n ∧ n ≤ (520000*k)*(520000*k) ∧
      2^k ≤ r ∧ ∃ (u : Fin r → Block n (3*k)) (v : Fin r → Block n (n-3*k)), Pattern u v := by
  have pos : 0 < k := by omega
  obtain ⟨c,large⟩ := exponential_fiber hk
  obtain ⟨roots,bg,hr,size,h⟩ := rectangle red pos c
  let n := bg.length + 4*k
  let r := (subsetClass k c).card
  let f : Fin r ≃ ↥(subsetClass k c) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have up : n ≤ (520000*k)*(520000*k) := by
    dsimp [n]
    norm_num at size
    nlinarith
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) large)
  have low := order_lower pos hr hs (h ⟨s,hs⟩ ⟨s,hs⟩).1
  refine ⟨n,r,by dsimp [n]; omega,low,up,large,?_⟩
  have both (i : Fin r) :
      left k roots (f i).val ∈ blocks n (3*k) ∧ right k bg (f i).val ∈ blocks n (n-3*k) := by
    obtain ⟨desc,valid,_⟩ := (h (f i) (f i)).1
    obtain ⟨ll,lr⟩ := block_lengths (bg:=bg) hr (f i).property (f i).property
    have bound := valid.2.2
    rw [List.length_append,ll,lr] at bound
    rw [List.pairwise_append] at desc
    refine ⟨blocks_spec.mpr ⟨ll,desc.1,?_⟩,
      blocks_spec.mpr ⟨by dsimp [n]; omega,desc.2.1,?_⟩⟩
    · intro x hx
      have := bound x (List.mem_append_left _ hx)
      dsimp [n]; omega
    · intro x hx
      have := bound x (List.mem_append_right _ hx)
      dsimp [n]; omega
  refine ⟨fun i => ⟨_,(both i).1⟩,fun i => ⟨_,(both i).2⟩,?_⟩
  intro i j
  exact ⟨(h (f j) (f i)).1,(h (f j) (f i)).2.trans f.injective.eq_iff⟩

/-- Explicit infinitely-often lower bound for the full matrix and its graphic
submatrix. The constant 520000 comes from the nineteen stellation rounds. -/
theorem rank_lower (red : ReductionFamily) (N : ℕ) :
    ∃ n a r : ℕ, N ≤ n ∧ 4 ≤ n ∧ 1 ≤ a ∧ a < n ∧
      2^(n.sqrt/520000) ≤ r ∧ r ≤ (K F n a).rank ∧
      ∃ (u : Fin r → Block n a) (v : Fin r → Block n (n-a)),
        Pattern u v ∧ ((K F n a).submatrix u v).rank = r := by
  let k := N+12
  obtain ⟨n,r,lt,lo,up,exp,u,v,p⟩ := rank_family red (k:=k) (by omega)
  have sq := Nat.sqrt_le_sqrt up
  rw [Nat.sqrt_eq] at sq
  have eq := p.rank F lt.le
  exact ⟨n,3*k,r,by omega,by omega,by omega,lt,
    (Nat.pow_le_pow_right (by decide) (show n.sqrt / 520000 ≤ k by omega)).trans exp,
    eq.ge.trans (Matrix.rank_submatrix_le _ _ _),u,v,p,eq⟩

/-- It suffices that a separated formula be correct on the graphic test
rectangle. No requirement is made on malformed or nongraphic input. -/
theorem product_lower {u : Fin r → Block n a} {v : Fin r → Block n (n-a)}
    (p : Pattern u v) (ha : a ≤ n) {b : ℕ}
    (g : Block n a → Fin b → F) (h : Fin b → Block n (n-a) → F)
    (formula : ∀ x y, Good (x.val ++ y.val) →
      K F n a x y = ∑ t, g x t * h t y) :
    r ≤ b := by
  let G := Matrix.of fun i t => g (u i) t
  let H := Matrix.of fun t j => h t (v j)
  have mul : (K F n a).submatrix u v = G * H := by
    ext i j
    exact formula _ _ (p i j).1
  have eq := p.rank F ha
  rw [mul] at eq
  exact eq.ge.trans ((Matrix.rank_mul_le_left G H).trans
    ((Matrix.rank_le_card_width G).trans (Fintype.card_fin _).le))

section Middle
omit [CharZero F]

/-- At or after the middle cut a column entry at least twelve would
force all a prefix entries to be at least twelve as well. -/
theorem middle_column (mid : n ≤ 2*a+1) {u : Block n a} {v : Block n (n-a)}
    (nz : K F n a u v ≠ 0) : ∀ x∈v.val, x ≤ 11 := by
  intro x hx
  by_contra! high
  have good : (u.val ++ v.val).Pairwise (·≥·) ∧ (u.val ++ v.val).sum = 6*n-12 := by
    by_contra bad
    exact nz (by rw [K,Matrix.of_apply,entry,ite_eq_right bad])
  have low (y) (hy : y∈u.val) : 12 ≤ y :=
    high.trans_le ((List.pairwise_append.mp good.1).2.2 y hy x hx)
  have bound := u.val.length_nsmul_le_sum _ low
  rw [smul_eq_mul,(blocks_spec.mp u.property).1] at bound
  have total := good.2
  rw [List.sum_append] at total
  have := List.le_sum_of_mem hx
  omega

private abbrev Short (n a : ℕ) := {v : Block n (n-a) // ∀ x∈v.val, x ≤ 11}

private def frequencies (v : Short n a) (i : Fin 11) : Fin (n+1) :=
  ⟨v.val.val.count (i.val+1),by
    have len := (blocks_spec.mp v.val.property).1
    have bound : v.val.val.count (i.val+1) ≤ v.val.val.length := List.count_le_length
    omega⟩

private theorem freq_inj : Function.Injective (@frequencies n a) := by
  intro v w eq
  apply Subtype.ext
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise' (blocks_spec.mp v.val.property).2.1
    (blocks_spec.mp w.val.property).2.1
  apply List.perm_iff_count.mpr
  intro x
  by_cases h : 0 < x ∧ x ≤ 11
  · let i : Fin 11 := ⟨x-1,by omega⟩
    have e := congrArg Fin.val (congrFun eq i)
    simpa only [frequencies,i,Nat.sub_add_cancel h.1] using e
  · have absent (u : Short n a) : x ∉ u.val.val := fun hx =>
      h ⟨((blocks_spec.mp u.val.property).2.2 x hx).1,u.property _ hx⟩
    rw [List.count_eq_zero.mpr (absent v),List.count_eq_zero.mpr (absent w)]

/-- The choice of cut matters. An explicit polynomial rank bound holds
at every cut a ≥ floor(n/2), over arbitrary fields. -/
theorem middle_rank (mid : n ≤ 2*a+1) : (K F n a).rank ≤ (n+1)^11 + 1 := by
  classical
  let code (v : Block n (n-a)) : Option (Short n a) :=
    if h : ∀ x∈v.val, x ≤ 11 then some ⟨v,h⟩ else none
  let A : Matrix (Block n a) (Option (Short n a)) F :=
    Matrix.of fun u v => match v with
      | none => 0
      | some w => K F n a u w.val
  have e : K F n a = A.submatrix id code := by
    ext u v
    by_cases h : ∀ x∈v.val, x ≤ 11
    · simp only [A,Matrix.submatrix_apply,Matrix.of_apply,code,dite_eq_left h,id_eq]
    · have zero : K F n a u v = 0 := by
        by_contra nz
        exact h (middle_column F mid nz)
      simp [A,code,h,zero]
  rw [e]
  refine (Matrix.rank_submatrix_le _ _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  rw [Fintype.card_option]
  have card := Fintype.card_le_of_injective _ (@freq_inj n a)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at card
  exact Nat.add_le_add_right card _

end Middle
end Recognition.RevisionRank
