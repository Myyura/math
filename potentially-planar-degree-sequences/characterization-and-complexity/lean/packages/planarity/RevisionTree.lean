import TraceDeterminant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! The determinant at an edge selection. First remove unselected identity
rows by a simultaneous permutation of rows and columns. The remaining
matrix is skew with two zero diagonal blocks. Every surviving Leibniz term
must match both index classes bijectively. When they have equal size,
the determinant is the square of the corresponding incidence minor. -/
namespace Recognition.RevisionTree
open TraceDeterminant Matrix Classical
noncomputable section

variable {E V R : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
  [CommRing R]

private def skew (A : Matrix V E R) : Matrix (E ⊕ V) (E ⊕ V) R :=
  fromBlocks 0 A.transpose (-A) 0

/-- If an edge and a vertex cannot be paired in both directions, the
zero blocks meet the support of every permutation. -/
private theorem unequal (A : Matrix V E R) (ne : Fintype.card E ≠ Fintype.card V) :
    (skew A).det = 0 := by
  rw [det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have vanishes : ∃ i, skew A (σ i) i = 0 := by
    by_contra! nonzero
    have left (i : E) : ∃ j : V, σ (.inl i) = .inr j := by
      cases h : σ (.inl i) with
      | inl k => exact False.elim (nonzero (.inl i) (by rw [h]; rfl))
      | inr k => exact ⟨k,rfl⟩
    have right (i : V) : ∃ j : E, σ (.inr i) = .inl j := by
      cases h : σ (.inr i) with
      | inl k => exact ⟨k,rfl⟩
      | inr k => exact False.elim (nonzero (.inr i) (by rw [h]; rfl))
    choose f hf using left
    choose g hg using right
    apply ne
    apply Nat.le_antisymm
    · apply Fintype.card_le_of_injective f
      exact fun i j h => Sum.inl.inj (σ.injective (by rw [hf,hf,h]))
    · apply Fintype.card_le_of_injective g
      exact fun i j h => Sum.inr.inj (σ.injective (by rw [hg,hg,h]))
  obtain ⟨i,hi⟩ := vanishes
  rw [Finset.prod_eq_zero (f:=fun j => skew A (σ j) j) (Finset.mem_univ i) hi,mul_zero]

private theorem unit_skew : (skew (1 : Matrix V V R)).det = 1 := by
  let I : Matrix V V R := 1
  have eq : fromBlocks I (-I) 0 I * skew I = fromBlocks I I (-I) 0 := by
    simp [skew,I,fromBlocks_multiply]
  have h := congrArg Matrix.det eq
  simp only [I,det_mul,det_fromBlocks_zero₂₁,det_one,one_mul,det_fromBlocks_one₁₁,
    Matrix.neg_mul,sub_neg_eq_add,zero_add] at h
  exact h

private theorem square (A : Matrix V V R) : (skew A).det = A.det ^ 2 := by
  let I : Matrix V V R := 1
  have eq : skew A =
      fromBlocks I 0 0 A * skew I * fromBlocks I 0 0 A.transpose := by
    simp [skew,I,fromBlocks_multiply]
  rw [eq,det_mul,det_mul,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁,unit_skew,
    det_one,det_transpose,one_mul,mul_one,pow_two]

private theorem change_index (A : Matrix V E R) (e : V ≃ E) :
    (skew A).det = (A.submatrix id e).det ^ 2 := by
  let f := Equiv.sumCongr e (Equiv.refl V)
  have h : (skew A).submatrix f f = skew (A.submatrix id e) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> rfl
  rw [←det_submatrix_equiv_self f (skew A),h,square]

private theorem remove_unused (B : Matrix V E R) (p : E → Prop) [DecidablePred p] :
    let D := diagonal (fun e => if p e then (1 : R) else 0)
    (fromBlocks (1-D) (D * B.transpose) (-B) 0).det =
      (skew (B.submatrix id (fun e : {e // p e} => e.val))).det := by
  let D := diagonal (fun e => if p e then (1 : R) else 0)
  let M := fromBlocks (1-D) (D * B.transpose) (-B) 0
  let S := {e // p e}
  let U := {e // ¬p e}
  let r : U ⊕ (S ⊕ V) ≃ E ⊕ V := (Equiv.sumAssoc U S V).symm.trans
    (Equiv.sumCongr ((Equiv.sumComm U S).trans (Equiv.sumCompl p)) (Equiv.refl V))
  let C : Matrix (S ⊕ V) U R := Matrix.of fun i j => M (r (.inr i)) (r (.inl j))
  let A : Matrix V S R := B.submatrix id Subtype.val
  have eq : M.submatrix r r = fromBlocks 1 0 C (skew A) := by
    ext i j
    rcases i with i|i|i <;> rcases j with j|j|j
    · change (1-D) i.val j.val = (1 : Matrix U U R) i j
      simp [D,diagonal_apply,one_apply,i.property,Subtype.val_inj]
    · change (1-D) i.val j.val = 0
      have ne : i.val ≠ j.val := fun h => i.property (h.symm ▸ j.property)
      simp [D,one_apply,ne]
    · change (D * B.transpose) i.val j = 0
      rw [Matrix.diagonal_mul]
      simp [i.property]
    · rfl
    · change (1-D) i.val j.val = 0
      simp [D,diagonal_apply,one_apply,i.property]
    · change (D * B.transpose) i.val j = B j i.val
      rw [Matrix.diagonal_mul]
      simp [i.property]
    · rfl
    · rfl
    · rfl
  change M.det = (skew A).det
  rw [←Matrix.det_submatrix_equiv_self r M,eq,det_fromBlocks_zero₁₂,det_one,one_mul]

abbrev Vert {n : Nat} (root : Fin n) := {v : Fin n // v ≠ root}
abbrev Chosen {n : Nat} (T : SimpleGraph (Fin n)) := {e : Pair n // selected T e}

def indicator {n : Nat} (T : SimpleGraph (Fin n)) (e : Pair n) : ℤ :=
  if selected T e then 1 else 0

/-- The only graph-specific inputs are the edge count of a tree and the
square-minor criterion for the reduced incidence matrix. -/
theorem det {n : Nat} (root : Fin n) (T : SimpleGraph (Fin n))
    (card : T.IsTree → Fintype.card (Chosen T) = Fintype.card (Vert root))
    (minor : ∀ e : Vert root ≃ Chosen T,
      let B : Matrix (Vert root) (Pair n) ℤ := MatrixTreeWeight.reducedIncidence root
      ((B.submatrix id (fun i => (e i).val)).det)^2 = if T.IsTree then 1 else 0) :
    let B : Matrix (Vert root) (Pair n) ℤ := MatrixTreeWeight.reducedIncidence root
    (fromBlocks (1 - diagonal (indicator T)) (diagonal (indicator T) * B.transpose)
      (-B) 0).det = if T.IsTree then 1 else 0 := by
  intro B
  unfold indicator
  rw [remove_unused B (selected T)]
  by_cases h : Fintype.card (Chosen T) = Fintype.card (Vert root)
  · let e := Fintype.equivOfCardEq h.symm
    rw [change_index _ e]
    exact minor e
  · rw [unequal _ h,ite_eq_right (mt card h)]

section Incidence
open LeanPool.K5MinorFreeChoosability
variable {n : Nat} (root : Fin n) (T : SimpleGraph (Fin n))

private theorem edge_card : Fintype.card (Chosen T) = Nat.card T.edgeSet := by
  let f : Chosen T ≃ TraceEdgeLabels.Edge T :=
    ⟨fun e => ⟨e.val.val,e.val.property,e.property⟩,
     fun e => ⟨⟨e.val,e.property.1⟩,e.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  let g := (Equiv.prodCongr f (Equiv.refl Bool)).trans (TraceEdgeLabels.darts T)
  have h := Nat.card_congr g
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_bool,
    card_dart_eq_two_mul,←card_edgeSet_eq_cycleCount] at h
  omega

private theorem vert_card : Fintype.card (Vert root) + 1 = n := by
  unfold Vert
  simp only [Ne,Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
  have := root.isLt
  omega

private theorem tree_iff :
    T.IsTree ↔ T.Connected ∧ Fintype.card (Chosen T) = Fintype.card (Vert root) := by
  rw [SimpleGraph.isTree_iff_connected_and_card,edge_card,Nat.card_fin]
  apply and_congr_right
  intro _
  have := vert_card root
  omega

private def unitAt (v : Fin n) (i : Vert root) : ℤ :=
  if i.val = v then 1 else 0

private def incidence (e : Vert root ≃ Chosen T) : Matrix (Vert root) (Vert root) ℤ :=
  let B : Matrix (Vert root) (Pair n) ℤ := MatrixTreeWeight.reducedIncidence root
  B.submatrix id (fun i => (e i).val)

variable (e : Vert root ≃ Chosen T)

private theorem column (i : Vert root) :
    (incidence root T e).col i =
      unitAt root (e i).val.val.2 - unitAt root (e i).val.val.1 := by
  funext j
  have lt := (e i).val.property
  simp only [col_apply,incidence,submatrix_apply,id_eq,MatrixTreeWeight.reducedIncidence,
    Pi.sub_apply,unitAt]
  split_ifs <;> omega

private theorem oriented {u v : Fin n} (lt : u < v) (adj : T.Adj u v) :
    ∃ x : Vert root → ℤ, incidence root T e *ᵥ x = unitAt root v - unitAt root u := by
  let a : Chosen T := ⟨⟨(u,v),lt⟩,adj⟩
  refine ⟨Pi.single (e.symm a) 1,?_⟩
  rw [Matrix.mulVec_single_one,column,e.apply_symm_apply]

private theorem along_edge {u v : Fin n} (adj : T.Adj u v) :
    ∃ x : Vert root → ℤ, incidence root T e *ᵥ x = unitAt root v - unitAt root u := by
  rcases lt_or_gt_of_ne adj.ne with h|h
  · exact oriented root T e h adj
  obtain ⟨x,hx⟩ := oriented root T e h adj.symm
  exact ⟨-x,by rw [mulVec_neg,hx,neg_sub]⟩

/-- Signed columns along a walk telescope. No choice of orientation of
the walk relative to the increasing vertex labels is required. -/
private theorem along_walk {u v : Fin n} (walk : T.Walk u v) :
    ∃ x : Vert root → ℤ, incidence root T e *ᵥ x = unitAt root v - unitAt root u := by
  induction walk with
  | nil => exact ⟨0,by rw [mulVec_zero,sub_self]⟩
  | cons adj _ ih =>
    obtain ⟨x,hx⟩ := along_edge root T e adj
    obtain ⟨y,hy⟩ := ih
    exact ⟨y+x,by rw [mulVec_add,hy,hx,sub_add_sub_cancel]⟩

private theorem connected (hc : T.Connected) : (incidence root T e).det ^ 2 = 1 := by
  let A := incidence root T e
  have basis (i : Vert root) : ∃ x : Vert root → ℤ, A *ᵥ x = unitAt root i.val := by
    obtain ⟨p⟩ := hc.preconnected root i.val
    obtain ⟨x,hx⟩ := along_walk root T e p
    have zero : unitAt root root = 0 := by funext j; simp [unitAt,j.property]
    rw [zero,sub_zero] at hx
    exact ⟨x,hx⟩
  choose f hf using basis
  let N := Matrix.of fun i j => f j i
  have inv : A * N = 1 := by
    ext i j
    change (A *ᵥ f j) i = _
    simp only [hf,one_apply,unitAt,Subtype.val_inj]
  have h := congrArg Matrix.det inv
  rw [det_mul,det_one] at h
  have unit : IsUnit A.det := IsUnit.of_mul_eq_one _ h
  change A.det ^ 2 = 1
  rcases Int.isUnit_iff.mp unit with h|h <;> rw [h] <;> decide

private theorem unit_dot (f : Fin n → ℤ) (h : f root = 0) (v : Fin n) :
    (fun i : Vert root => f i.val) ⬝ᵥ unitAt root v = f v := by
  by_cases hv : v=root
  · subst v
    have zero : unitAt root root = 0 := by funext j; simp [unitAt,j.property]
    rw [h,zero,dotProduct_zero]
  let j : Vert root := ⟨v,hv⟩
  rw [dotProduct,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [unitAt,j]
  intro i _ hi
  have ne : i.val ≠ v := fun e => hi (Subtype.ext e)
  simp [unitAt,ne]

/-- The indicator of the complement of the root component is a nonzero
left null vector. -/
private theorem disconnected (hc : ¬T.Connected) : (incidence root T e).det = 0 := by
  let f (v : Fin n) : ℤ := if T.Reachable root v then 0 else 1
  have hroot : f root = 0 := ite_eq_left SimpleGraph.Reachable.rfl
  have same {u v} (h : T.Adj u v) : f u = f v := by
    have iff : T.Reachable root u ↔ T.Reachable root v :=
      ⟨fun p => p.trans h.reachable, fun p => p.trans h.symm.reachable⟩
    simp only [f,iff]
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨fun i : Vert root => f i.val,?_,?_⟩
  · intro zero
    have reaches (v : Fin n) : T.Reachable root v := by
      by_cases hv : v=root
      · subst v; exact SimpleGraph.Reachable.rfl
      have hz := congrFun zero ⟨v,hv⟩
      change f v = 0 at hz
      by_contra no
      simp [f,no] at hz
    exact hc ((SimpleGraph.connected_iff T).mpr
      ⟨fun u v => (reaches u).symm.trans (reaches v),⟨root⟩⟩)
  · funext i
    rw [vecMul_apply,column,dotProduct_sub,unit_dot _ _ hroot,unit_dot _ _ hroot,
      same (e i).property,sub_self]
    rfl

theorem minor_square :
    let B : Matrix (Vert root) (Pair n) ℤ := MatrixTreeWeight.reducedIncidence root
    ((B.submatrix id (fun i => (e i).val)).det)^2 = if T.IsTree then 1 else 0 := by
  change (incidence root T e).det ^ 2 = _
  have card := Fintype.card_congr e.symm
  by_cases hc : T.Connected
  · rw [connected _ _ _ hc,ite_eq_left ((tree_iff root T).mpr ⟨hc,card⟩)]
  · rw [disconnected _ _ _ hc,ite_eq_right (fun h => hc h.connected)]
    decide

/-- An arbitrary edge choice contributes precisely its tree indicator. -/
theorem det_exact :
    let B : Matrix (Vert root) (Pair n) ℤ := MatrixTreeWeight.reducedIncidence root
    (fromBlocks (1 - diagonal (indicator T)) (diagonal (indicator T) * B.transpose)
      (-B) 0).det = if T.IsTree then 1 else 0 :=
  det root T (fun h => ((tree_iff root T).mp h).2) (minor_square root T)

end Incidence

def indicatorRing (R : Type*) [CommRing R] {n : Nat} (T : SimpleGraph (Fin n)) (e : Pair n) : R :=
  if selected T e then 1 else 0

theorem det_ring (R : Type*) [CommRing R] {n : Nat} (root : Fin n) (T : SimpleGraph (Fin n)) :
    let B : Matrix (Vert root) (Pair n) R := MatrixTreeWeight.reducedIncidence root
    (fromBlocks (1 - diagonal (indicatorRing R T)) (diagonal (indicatorRing R T) * B.transpose)
      (-B) 0).det = if T.IsTree then 1 else 0 := by
  intro B
  let A : Matrix (Vert root) (Pair n) ℤ := MatrixTreeWeight.reducedIncidence root
  let f := Int.castRingHom R
  have entry (i : Vert root) (j : Pair n) : f (A i j) = B i j := by
    simp only [A,B,MatrixTreeWeight.reducedIncidence,apply_ite f,map_neg,map_one,map_zero]
  have bit (i : Pair n) : f (indicator T i) = indicatorRing R T i := by
    simp only [indicator,indicatorRing,apply_ite f,map_one,map_zero]
  have h := congrArg f (det_exact root T)
  rw [RingHom.map_det,apply_ite f,map_one,map_zero] at h
  refine Eq.trans ?_ h
  congr 1
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp only [RingHom.mapMatrix_apply,Matrix.map_apply,fromBlocks_apply₁₁,
      Matrix.sub_apply,one_apply,diagonal_apply,map_sub,apply_ite f,map_one,map_zero,bit]
  · change (diagonal (indicatorRing R T) * B.transpose) i j =
      f ((diagonal (indicator T) * A.transpose) i j)
    rw [diagonal_mul,diagonal_mul,map_mul,bit,transpose_apply,transpose_apply,entry]
  · change -B i j = f (-A i j)
    rw [map_neg,entry]
  · exact (map_zero f).symm

end
end Recognition.RevisionTree
