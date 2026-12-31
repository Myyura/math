import HalfBound.Assembly
import SparseBoundary.GraphPairInsertion

/-! Growing a string of tetrahedra at a marked cubic edge. Each new
tetrahedron leaves a fresh marked cubic edge and turns both old ends
from degree three into degree five. The last edge can be raised to g
using g − 3 parallel paths. -/
namespace HalfBound.Strict
open SparseBoundary SparseBoundary.Graph

private def roof {n : ℕ} (K : Graph n) (a b : Fin n) : Graph (n+2) :=
  adjoinRow (Fin.cases true (pairRow a b)) (K.parallelPath a b)

private theorem roof_planar {n : ℕ} {K : Graph n} (hp : K.Planar) {a b : Fin n}
    (edge : K.adj a b=true) : (roof K a b).Planar := by
  apply clique_sum_edge hp a b edge
  · intro i j
    simp only [roof,parallelPath,adjoin_adj,incident,Fin.cases_succ]
    exact id
  · intro x
    refine Fin.cases ?_ (fun v => ?_) x
    · intro _ v; simp [roof,incident,pairRow]
    · refine Fin.cases ?_ (fun y => ?_) v
      · intro _ v; simp only [roof,parallelPath,adjoin_adj,incident,Fin.cases_succ,Fin.cases_zero,
          pairRow,Bool.or_eq_true,beq_iff_eq]; exact id
      · intro hv; simp at hv

private theorem roof_degrees {n : ℕ} {K : Graph n} {a b : Fin n} (edge : K.adj a b=true) :
    (roof K a b).degree 0=3 ∧ (roof K a b).degree (0 : Fin (n+1)).succ=3 ∧
      ∀ v : Fin n, (roof K a b).degree v.succ.succ =
        K.degree v + if pairRow a b v then 2 else 0 := by
  have ne : a≠b := by rintro rfl; simp at edge
  constructor
  · rw [roof,degree_adjoin_zero,List.finRange_succ]
    simp only [List.filter_cons,Fin.cases_zero,ite_true,List.length_cons,List.filter_map,List.length_map]
    change ((List.finRange n).filter (pairRow a b)).length+1=3
    rw [row_two a b ne]
  constructor
  · rw [roof,degree_adjoin_succ,parallelPath_new_degree edge]; rfl
  · intro v
    rw [roof,degree_adjoin_succ,parallelPath_old_degree,Fin.cases_succ]
    cases pairRow a b v <;> rfl

private def row {n : ℕ} (K : Graph n) (a b : Fin n) (k : ℕ) : List ℕ :=
  List.ofFn (fun v => K.degree v + if pairRow a b v then k else 0)

private def Marked (d : List ℕ) : Prop :=
  ∃ (n : ℕ) (K : Graph n) (a b : Fin n), K.Planar ∧ K.adj a b=true ∧
    ∀ k, (row K a b k).Perm ((3+k)::(3+k)::d)

private theorem row_head {n : ℕ} {K : Graph (n+2)} {r : ℕ}
    (a : K.degree 0=r) (b : K.degree (0 : Fin (n+1)).succ=r) (k : ℕ) :
    row K 0 (0 : Fin (n+1)).succ k =
      (r+k)::(r+k)::List.ofFn (fun i : Fin n => K.degree i.succ.succ) := by
  rw [row,List.ofFn_succ,List.ofFn_succ]
  simp only [a,b,pairRow, Bool.or_eq_true, beq_iff_eq, true_or, or_true, ite_true,
    Fin.succ_ne_zero, Fin.succ_inj, or_self, ite_false, Nat.add_zero]

private theorem Marked.next {d : List ℕ} (p : Marked d) : Marked (5::5::d) := by
  obtain ⟨n,K,a,b,plan,edge,degs⟩ := p
  obtain ⟨d₀,d₁,ds⟩ := roof_degrees edge
  refine ⟨_,roof K a b,0,(0 : Fin (n+1)).succ,roof_planar plan edge,?_,?_⟩
  · simp only [roof,adjoin_adj,incident,Fin.cases_succ,Fin.cases_zero]
  · intro k
    rw [row_head d₀ d₁,show (fun i : Fin n => (roof K a b).degree i.succ.succ) =
      (fun v => K.degree v + if pairRow a b v then 2 else 0) from funext ds]
    exact ((degs 2).cons _).cons _

private theorem Marked.close {d : List ℕ} (p : Marked d) {g : ℕ} (hg : 3≤g) :
    Planaric (List.replicate (g-3) 2 ++ g::g::d) := by
  obtain ⟨n,K,a,b,plan,edge,degs⟩ := p
  let E := List.replicate (g-3) (a,b)
  have pp := expanded_planaric plan E (by
    intro e he; rw [List.eq_of_mem_replicate he]; exact edge)
  have inc (i : Fin n) : increments E i = if pairRow a b i then g-3 else 0 := by
    simp [E,increments,List.countP_replicate]
  simp only [inc,E,List.length_replicate] at pp
  have ok := degs (g-3)
  rw [show 3+(g-3)=g by omega] at ok
  exact (planaric_perm (ok.append_left _)).mp pp

private theorem marked_of_single {d : List ℕ} (hp : Planaric (2::d)) : Marked (2::d) := by
  obtain ⟨G,real,planar⟩ := hp
  let z : Fin (2::d).length := 0
  have hz : G.degree z=2 := real 0
  have positive : 0<G.degree z := by omega
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp positive
  have adj : G.adj z v=true := (List.mem_filter.mp hv).2
  let H := G.subdivide z v
  have edge : H.adj 0 z.succ=true := by simp [H,subdivide,incident,pairRow]
  let F := H.parallelPath 0 z.succ
  have h0 : H.degree 0=2 := subdivide_new_degree adj
  have h1 : H.degree z.succ=2 := (subdivide_old_degree adj z).trans hz
  refine ⟨_,F,(0:Fin ((2::d).length+1)).succ,z.succ.succ,
    parallelPath_planar (subdivide_planar planar adj) edge,?_,?_⟩
  · simp only [F,parallelPath,adjoin_adj,incident,Fin.cases_succ,edge]
  · intro k
    have rowF : row F (0:Fin ((2::d).length+1)).succ z.succ.succ k =
        2::(3+k)::(3+k)::d := by
      rw [row,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ]
      have f0 : F.degree 0=2 := parallelPath_new_degree edge
      refine congrArg₂ List.cons ?_ ?_
      · simp [f0,pairRow,Ne.symm (Fin.succ_ne_zero z.succ)]
      refine congrArg₂ List.cons ?_ ?_
      · simp only [F,parallelPath_old_degree,h0,pairRow,beq_self_eq_true,Bool.true_or,Bool.toNat_true,ite_true]
      refine congrArg₂ List.cons ?_ ?_
      · change F.degree z.succ.succ + (if pairRow (0:Fin ((2::d).length+1)).succ z.succ.succ z.succ.succ then k else 0) = _
        simp only [F,parallelPath_old_degree,h1,pairRow,beq_self_eq_true,Bool.or_true,Bool.toNat_true,ite_true]
      apply List.ext_getElem
      · simp
      · intro j hj hj'
        let i : Fin d.length := ⟨j,hj'⟩
        have hh : H.degree i.succ.succ = d[j] :=
          (subdivide_old_degree adj i.succ).trans (real i.succ)
        have ne : i.succ ≠ z := Fin.succ_ne_zero _
        simp only [List.getElem_ofFn]
        change F.degree i.succ.succ.succ +
          (if pairRow (0:Fin ((2::d).length+1)).succ z.succ.succ i.succ.succ.succ then k else 0) = d[j]
        simp only [F,parallelPath_old_degree,hh,pairRow,Bool.or_eq_true, beq_iff_eq,
          Fin.succ_inj, Fin.succ_ne_zero, ne, or_self, ite_false, Nat.add_zero]
        simp [ne]
    rw [rowF]
    exact (List.perm_middle (l₁:=[3+k,3+k]) (l₂:=d) (a:=2)).symm

private theorem marked_of_pair {d : List ℕ} (hp : Planaric (2::2::d)) : Marked (2::d) := by
  obtain ⟨G,real,plan⟩ := hp
  have deg : G.degree 0=2 := real 0
  let K := G.restrict Fin.succ
  have kp : K.Planar := planar_restrict plan _ (fun i j => Fin.succ_inj.mp)
  obtain ⟨a,b,ne,eqn⟩ := degree_two_root deg
  have eqn' : G=K.parallelPath a b := eqn
  have degrees (i : Fin (2::d).length) : (K.parallelPath a b).degree i.succ=(2::d)[i] := by
    rw [← eqn']; exact real _
  by_cases adjacent : K.adj a b=true
  · obtain ⟨d₀,d₁,ds⟩ := diamond_degrees adjacent
    refine ⟨_,_,_,_,diamond_planar kp adjacent,diamond_edge ..,?_⟩
    intro k
    rw [row_head d₀ d₁]
    have eq : List.ofFn (fun v => (K.diamond a b).degree v.succ.succ) = 2::d := by
      apply List.ext_getElem
      · simp
      · intro i _ hi
        exact (List.getElem_ofFn ..).trans ((ds ⟨i,hi⟩).trans (degrees _))
    rw [eq]
  · obtain ⟨H,ph,dh⟩ := smooth_root ne (Bool.eq_false_iff.mpr adjacent) (eqn' ▸ plan)
    apply marked_of_single
    exact ⟨H,fun i => (dh i).trans (degrees i),ph⟩

theorem chain_pair {s g : ℕ} {d : List ℕ} (p : Planaric (List.replicate s 2 ++ d))
    (hs : 2≤s) (hg : 3≤g) (j : ℕ) :
    Planaric (List.replicate (s+g-4) 2 ++ (g :: g :: (List.replicate (2*j) 5 ++ d))) := by
  have shape : List.replicate s 2 ++ d=2::2::(List.replicate (s-2) 2 ++ d) := by
    conv => lhs; rw [show s=s-2+2 by omega,List.replicate_succ,List.replicate_succ]
    rfl
  have start := marked_of_pair (shape ▸ p)
  have next (r : ℕ) : Marked (List.replicate (2*r) 5 ++ 2::(List.replicate (s-2) 2 ++ d)) := by
    induction r with
    | zero => simpa using start
    | succ r ih =>
      rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ]
      exact ih.next
  have final := (next j).close hg
  apply (planaric_perm _).mp final
  apply Multiset.coe_eq_coe.mp
  simp only [←Multiset.coe_add,Multiset.coe_replicate,←Multiset.cons_coe,← Multiset.singleton_add]
  rw [show Multiset.replicate (s+g-4) 2 = Multiset.replicate (g-3) 2 +
      (Multiset.replicate (s-2) 2 + {2}) by
      rw [add_comm (Multiset.replicate (s-2) _),Multiset.singleton_add,←Multiset.replicate_succ,←Multiset.replicate_add]; congr 1; omega]
  ac_rfl

end HalfBound.Strict
#print axioms HalfBound.Strict.chain_pair
