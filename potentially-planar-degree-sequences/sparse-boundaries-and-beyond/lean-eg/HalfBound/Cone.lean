import SparseBoundary.FanCone
import SparseBoundary.GraphWeighted

/-! An attachment which supplies k incidences to one apex, using k-2
vertices of degree five and four twos. We use the existing square-cone
planarity theorem. Its private degree computation is recalled here. -/

namespace HalfBound
open SparseBoundary Graph Fan

private def squareAdj (a b : Nat) : Bool :=
  decide (a≠b ∧ (a=0 ∨ b=0 ∨ (a≤b+2 ∧ b≤a+2)))

private theorem square_adj (q : Nat) (i j : Fin (q+1)) :
    (squareCone q).adj i j = squareAdj i.val j.val := by
  change (ofRelation (fun x y : Fin (q+1) => squareAdj x.val y.val)).adj i j = _
  apply adj_ofRelation
  · intro x y; simp only [squareAdj,decide_eq_decide]; omega
  · intro x; simp [squareAdj]

@[simp] private theorem square_spoke (q : Nat) (i : Fin q) :
    (squareCone q).adj 0 i.succ=true := by simp [square_adj,squareAdj]

private theorem square_hub_degree (q : Nat) : (squareCone q).degree 0=q := by
  simp [degree,List.finRange_succ,List.filter_eq_self.mpr]

private def near (i j : Nat) := decide (i≠j ∧ i≤j+2 ∧ j≤i+2)

private theorem count_near (n j : Nat) :
    (List.range n).countP (near j)=
      (if 1≤j ∧ j≤n then 1 else 0)+(if 2≤j ∧ j≤n+1 then 1 else 0)+
      (if j+1<n then 1 else 0)+(if j+2<n then 1 else 0) := by
  induction n with
  | zero => simp (disch := omega) only [List.range_zero,List.countP_nil,ite_eq_right]
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    simp only [List.countP_cons,List.countP_nil,near,decide_eq_true_eq]
    repeat' split <;> try omega

private def base (q i : Nat) : Nat := 1+(if 1≤i then 1 else 0)+(if 2≤i then 1 else 0)+
    (if i+1<q then 1 else 0)+(if i+2<q then 1 else 0)

private theorem square_path_degree (q : Nat) (i : Fin q) :
    (squareCone q).degree i.succ=base q i.val := by
  have tail (j : Fin q) : (squareCone q).adj i.succ j.succ=near i.val j.val := by
    simp [square_adj,squareAdj,near,Fin.val_succ]
  have back : (squareCone q).adj i.succ 0=true := (adj_comm ..).trans (square_spoke ..)
  have vals : (List.finRange q).map Fin.val=List.range q := by apply List.ext_getElem <;> simp
  have hf : ((List.finRange q).filter (fun j => near i.val j.val)).length=
      (List.range q).countP (near i.val) := by
    rw [← vals,List.countP_eq_length_filter,List.filter_map,List.length_map]; rfl
  rw [degree,List.finRange_succ,List.filter_cons,ite_eq_left back,List.length_cons,
    List.filter_map,List.length_map]
  rw [show (squareCone q).adj i.succ ∘ Fin.succ=(fun j => near i.val j.val) from funext tail,hf,count_near]
  simp (disch := omega) only [show i.val≤q by omega,show i.val≤q+1 by omega,and_true,base]
  omega


private theorem fullCone (q : Nat) (hq : 4 ≤ q) :
    Planaric ((q+2)::(List.replicate q 5 ++ List.replicate 4 2)) := by
  let l : Fin q := ⟨0, by omega⟩
  let l' : Fin q := ⟨1, by omega⟩
  let r : Fin q := ⟨q-1, by omega⟩
  let r' : Fin q := ⟨q-2, by omega⟩
  let pieces := [(0, l.succ), (l.succ, l'.succ), (0, r.succ), (r.succ, r'.succ)]
  have allowed : ∀ e ∈ pieces, (squareCone q).adj e.1 e.2=true := by
    intro e he
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;>
      simp [square_adj,squareAdj,l,l',r,r'] <;> omega
  have apex : (squareCone q).degree 0 + increments pieces 0 = q+2 := by
    simp [square_hub_degree,increments,pieces,pairRow,Ne.symm (Fin.succ_ne_zero _)]
  have path (i : Fin q) :
      (squareCone q).degree i.succ + increments pieces i.succ = 5 := by
    rw [square_path_degree]
    simp only [increments,pieces,List.countP_cons,List.countP_nil,pairRow,
      Bool.or_eq_true,beq_iff_eq,Fin.succ_inj,Fin.succ_ne_zero,false_or,base]
    dsimp [l,l',r,r']
    simp only [Fin.ext_iff]
    grind
  have prof : List.ofFn (fun i => (squareCone q).degree i + increments pieces i) =
      (q+2)::List.replicate q 5 := by
    rw [List.ofFn_succ,apex]
    congr 1
    apply List.eq_replicate_iff.mpr
    simp [List.mem_ofFn,path]
  have sol := expanded_planaric (square_cone_planar q) pieces allowed
  rw [prof] at sol
  have per : (List.replicate 4 2 ++ (q+2)::List.replicate q 5).Perm
      ((q+2)::(List.replicate q 5 ++ List.replicate 4 2)) :=
    List.perm_append_comm
  exact (planaric_perm per).mp sol

/-- The graph used to supply the residual demand at the apex. -/
theorem cone (k : Nat) (size : 6 ≤ k) (_even : k % 2 = 0) :
    Planaric (k::(List.replicate (k-2) 5 ++ List.replicate 4 2)) := by
  have sol := fullCone (k-2) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ k)] at sol

/-- Fill each missing incidence by adding a two on a spoke. When q = 2
or 3 the end pairs overlap, with the same total multiplicity of six. -/
theorem spoke_cone (q : Nat) (hq : 2 ≤ q) :
    Planaric ((q+6)::(List.replicate q 5 ++ List.replicate 6 2)) := by
  let l : Fin q := ⟨0, by omega⟩
  let l' : Fin q := ⟨1, by omega⟩
  let r : Fin q := ⟨q-1, by omega⟩
  let r' : Fin q := ⟨q-2, by omega⟩
  let pieces : List (Fin (q+1) × Fin (q+1)) := [(0, l.succ), (0, l.succ), (0, l'.succ),
    (0, r.succ), (0, r.succ), (0, r'.succ)]
  have allowed : ∀ e ∈ pieces, (squareCone q).adj e.1 e.2=true := by
    intro e he
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> exact square_spoke ..
  have apex : (squareCone q).degree 0 + increments pieces 0 = q+6 := by
    simp [square_hub_degree,increments,pieces,pairRow]
  have path (i : Fin q) :
      (squareCone q).degree i.succ + increments pieces i.succ = 5 := by
    rw [square_path_degree]
    simp only [increments,pieces,List.countP_cons,List.countP_nil,pairRow,
      Bool.or_eq_true,beq_iff_eq,Fin.succ_inj,Fin.succ_ne_zero,false_or,base]
    dsimp [l,l',r,r']
    simp only [Fin.ext_iff]
    grind
  have prof : List.ofFn (fun i => (squareCone q).degree i + increments pieces i) =
      (q+6)::List.replicate q 5 := by
    rw [List.ofFn_succ,apex]
    congr 1
    apply List.eq_replicate_iff.mpr
    simp [List.mem_ofFn,path]
  have sol := expanded_planaric (square_cone_planar q) pieces allowed
  rw [prof] at sol
  have per : (List.replicate 6 2 ++ (q+6)::List.replicate q 5).Perm
      ((q+6)::(List.replicate q 5 ++ List.replicate 6 2)) :=
    List.perm_append_comm
  exact (planaric_perm per).mp sol

end HalfBound
