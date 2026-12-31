import HalfBound.Patch
import HalfBound.Delay

/-!
Once two adjacent cubic vertices have been inserted along an edge,
the edge between them can carry an arbitrary number of pairs of fives.
Each new tetrahedron raises the previous pair from three to five and
leaves a new cubic pair. A last two-edge path can raise that pair to four.
-/
namespace HalfBound.Strict
open SparseBoundary SparseBoundary.Graph PlanarDegreeSequences.EdgePatch
open private patch_prepend_two patch_prepend_pair patch_ordinary from HalfBound.Patch
set_option maxHeartbeats 500000

variable {n : ℕ} {G : Graph n} {u v : Fin n} {d : Multiset ℕ} {k : ℕ}

/-- Continue a patch on the transverse edge. Only the very first tetrahedron
may remove the attachment edge. -/
private theorem on_pair (hp : G.Planar) (he : G.adj u v=true) (del : Bool)
    (make : ∀ {N : ℕ} {H : Graph N} {x y : Fin N}, H.Planar → H.adj x y=true →
       Nonempty (Patch H x y k d)) :
    Nonempty (Patch G u v (2-del.toNat) ((3+k)::ₘ(3+k)::ₘd)) := by
  have build (F : Graph (n+2)) (plan : F.Planar)
      (edge : F.adj 0 (0 : Fin (n+1)).succ=true)
      (tip : F.degree 0=3) (top : F.degree (0 : Fin (n+1)).succ=3)
      (old : ∀ i : Fin n, F.degree i.succ.succ =
        G.degree i + (if i=u ∨ i=v then 2-del.toNat else 0))
      (keep : ∀ i j, G.adj i j = true →
        ¬ ((i=u ∧ j=v) ∨ (i=v ∧ j=u)) → F.adj i.succ.succ j.succ.succ=true) :
      Nonempty (Patch G u v (2-del.toNat) ((3+k)::ₘ(3+k)::ₘd)) := by
    obtain ⟨p⟩ := make plan edge
    refine ⟨⟨p.n',p.H,fun i => p.f i.succ.succ,
      p.inj.comp ((Fin.succ_injective _).comp (Fin.succ_injective _)), ?_, ?_, p.plane, ?_⟩⟩
    · intro i j h ne
      exact p.keep _ _ (keep i j h ne) (by simp)
    · intro i
      simp only [p.deg,old,Fin.succ_ne_zero,Fin.succ_inj,or_self,ite_false,Nat.add_zero]
    · rw [p.extra,map_succ,map_succ]
      simp only [Function.comp_apply,p.deg,tip,top,true_or,or_true,ite_true,
        Multiset.cons_add,Multiset.add_cons]
  cases del
  · obtain ⟨tip,top⟩ := twins_new he true
    refine build _ (twins_planar hp he true)
      (by simp only [twins,adjoin_adj,incident,Fin.cases_zero,Fin.cases_succ]) tip top ?_ ?_
    · intro i
      rw [twins_old]
      by_cases h : i=u ∨ i=v <;> simp [pairRow,Bool.toNat,h]
    · intro i j h _
      simpa [twins,parallelPath,incident] using h
  · obtain ⟨tip,top,old⟩ := diamond_degrees he
    refine build _ (diamond_planar hp he) (diamond_edge ..) tip top ?_ ?_
    · intro i
      rw [old,parallelPath_old_degree]
      by_cases h : i=u ∨ i=v <;> simp [pairRow,Bool.toNat,h]
    · intro i j h ne
      simp [diamond,subdivide,adjoin_adj,incident,erase_adj,eraseRel,h]; grind

private theorem one_chain (hp : G.Planar) (he : G.adj u v=true) (del : Bool) (j z : ℕ) :
    Nonempty (Patch G u v (2-del.toNat)
      (Multiset.replicate (2*j) 5 + ((3+z)::ₘ(3+z)::ₘMultiset.replicate z 2))) := by
  induction j generalizing n del with
  | zero =>
    simp only [Nat.mul_zero,Multiset.replicate_zero,zero_add]
    apply on_pair hp he del
    intro N H x y p e
    simpa using patch_ordinary p e 0 z false
  | succ j ih =>
    rw [Nat.mul_succ,Multiset.replicate_succ,Multiset.replicate_succ,
      Multiset.cons_add,Multiset.cons_add]
    apply on_pair (k:=2) hp he del
    intro N H x y p e
    exact ih p e false
private theorem prepend_four (hp : G.Planar) (he : G.adj u v=true)
    (make : ∀ {N : ℕ} {H : Graph N} {x y : Fin N}, H.Planar → H.adj x y=true →
       Nonempty (Patch H x y k d)) :
    Nonempty (Patch G u v (k+2) (2::ₘ4::ₘ4::ₘd)) := by
  let H := twins G u v true
  let y := (0 : Fin (n+1)).succ
  have e : H.adj 0 y=true := by
    simp only [H,y,twins,adjoin_adj,incident,Fin.cases_zero,Fin.cases_succ]
  have w : H.adj u.succ.succ v.succ.succ = true := by
    simpa [H,twins,parallelPath,incident] using he
  have q : (H.parallelPath 0 y).adj u.succ.succ.succ v.succ.succ.succ=true := by
    simpa [parallelPath,incident] using w
  obtain ⟨p⟩ := make (parallelPath_planar (twins_planar hp he true) e) q
  refine ⟨⟨p.n',p.H,fun i => p.f i.succ.succ.succ,
    p.inj.comp ((Fin.succ_injective _).comp
      ((Fin.succ_injective _).comp (Fin.succ_injective _))), ?_, ?_,p.plane,?_⟩⟩
  · intro i j h ne
    exact p.keep _ _ (by simpa [H,twins,parallelPath,incident] using h) (by simpa using ne)
  · intro i
    simp only [p.deg,Fin.succ_inj,parallelPath_old_degree,twins_old]
    by_cases h : i=u ∨ i=v <;>
      simp [y,pairRow,Bool.toNat,h,-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one']
    omega
  · obtain ⟨tip,top⟩ := twins_new he true
    rw [p.extra,map_succ,map_succ,map_succ]
    simp only [Function.comp_apply,p.deg,Ne.symm (Fin.succ_ne_zero _),Fin.succ_inj,
      or_self,ite_false,Nat.add_zero,parallelPath_new_degree e,parallelPath_old_degree,
      H,y,tip,top,pairRow,beq_self_eq_true,Bool.true_or,Bool.or_true,
      Multiset.cons_add,Multiset.add_cons]
    rfl

private theorem just_fours (hp : G.Planar) (he : G.adj u v=true) (b j : ℕ) (del : Bool)
    (pos : 0<b) :
    Nonempty (Patch G u v (2*b-del.toNat) (extrasD 0 (2*b) (2*j) b)) := by
  induction b generalizing n with
  | zero => omega
  | succ b ih =>
    by_cases first : b=0
    · subst b
      have h := one_chain hp he del j 1
      simpa [extrasD,Multiset.replicate_succ,Multiset.add_cons,Multiset.cons_add] using h
    · rw [show 2*(b+1)-del.toNat=2*b-del.toNat+2 by cases del <;> simp <;> omega]
      unfold extrasD
      rw [Nat.mul_succ,Multiset.replicate_succ,Multiset.replicate_succ,Multiset.replicate_succ 2]
      simp only [Multiset.add_cons,Multiset.cons_add]
      have pr := prepend_four (k:=2*b-del.toNat) (d:=extrasD 0 (2*b) (2*j) b) hp he
        (fun p e => ih p e (by omega))
      simpa only [extrasD,Multiset.add_cons,Multiset.cons_add,Multiset.cons_swap] using pr
/-- A nonempty collection of cubic and quartic pairs on one edge.
Any number of pairs of fives can be inserted before the final pair. -/
theorem chain_patch (hp : G.Planar) (he : G.adj u v=true) (a b j t : ℕ) (del : Bool)
    (non : 0<a+b) :
    Nonempty (Patch G u v (2*(a+b)-del.toNat+t)
      (extrasD (2*a) (2*b) (2*j) (t+b))) := by
  induction t generalizing n with
  | succ t ih =>
    obtain ⟨p⟩ := ih (parallelPath_planar hp he)
      (u:=u.succ) (v:=v.succ) (by simpa [parallelPath,incident] using he)
    rw [←Nat.add_assoc]
    simpa only [extrasD,show t+1+b=t+b+1 by omega,Multiset.replicate_succ 2,
      Multiset.add_cons] using patch_prepend_two he p
  | zero =>
    rw [Nat.add_zero,Nat.zero_add]
    induction a generalizing n with
    | zero =>
      rw [Nat.zero_add,Nat.mul_zero]
      exact just_fours hp he b j del (by omega)
    | succ a ih =>
      by_cases first : a+b=0
      · obtain ⟨rfl,rfl⟩ := show a=0 ∧ b=0 by omega
        simpa [extrasD,Multiset.replicate_succ,Multiset.add_cons,Multiset.cons_add,add_comm (Multiset.replicate (2*j) 5) ({3} : Multiset ℕ),Multiset.singleton_add]
          using one_chain hp he del j 0
      obtain ⟨p⟩ := ih (by omega) (twins_planar hp he true)
        (u:=u.succ.succ) (v:=v.succ.succ) (by simpa [twins,parallelPath,incident] using he)
      rw [show 2*(a+1+b)-del.toNat=2*(a+b)-del.toNat+2 by cases del <;> simp <;> omega]
      simpa only [extrasD,Nat.mul_succ,Multiset.replicate_succ,Multiset.cons_add]
        using patch_prepend_pair he p

#print axioms chain_patch
end HalfBound.Strict
