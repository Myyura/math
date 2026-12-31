import HalfBound.ExactGlue
import HalfBound.Assembly
import SparseBoundary.GraphRootTwo

/-!
A planar graph with an edge can take the place of one two.
For a path a-z-b and an edge xy of the second graph, the result has
ax and by in place of z and xy.  The separating pair b,x allows us to
project each forbidden minor model into one of the two original sides.
On the first side x takes the role of z.  On the second side b is the
point subdividing xy.  Both projections have the separator edge bx.
-/
namespace HalfBound.Strict
open SparseBoundary Graph
open private EdgeSum.split_minor EdgeSum.project EdgeSum.Robust from HalfBound.ExactGlue
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Splice
variable {n m : ℕ}

private def cross (a b : Fin n) (x y : Fin m) (i : Fin n) (j : Fin m) : Bool :=
  (i == a && j == x) || (i == b && j == y)

private def rel (K : Graph n) (H : Graph m) (a b : Fin n) (x y : Fin m) :
    Fin (n+m) → Fin (n+m) → Bool :=
  Fin.addCases
    (fun i => Fin.addCases (K.adj i) (cross a b x y i))
    (fun j => Fin.addCases (fun i => cross a b x y i j) ((H.eraseEdge x y).adj j))

private def build (K : Graph n) (H : Graph m) (a b : Fin n) (x y : Fin m) : Graph (n+m) :=
  ofRelation (rel K H a b x y)

private theorem adj (K : Graph n) (H : Graph m) (a b : Fin n) (x y : Fin m)
    (u v : Fin (n+m)) :
    (build K H a b x y).adj u v = rel K H a b x y u v := by
  apply adj_ofRelation
  · intro p q
    refine Fin.addCases (fun i => ?_) (fun i => ?_) p <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) q <;>
      simp [rel,K.adj_comm,(H.eraseEdge x y).adj_comm]
  · intro p
    refine Fin.addCases (fun i => ?_) (fun j => ?_) p <;> simp [rel]

private theorem diff (i : Fin n) (j : Fin m) :
    i.castAdd m ≠ j.natAdd n := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

private theorem planar {K : Graph n} {H : Graph m} {a b : Fin n} {x y : Fin m}
    (gp : (K.parallelPath a b).Planar) (hp : H.Planar) (xy : H.adj x y = true) :
    (build K H a b x y).Planar := by
  let F := build K H a b x y
  let A := b.castAdd m
  let B := x.natAdd n
  let P := fun z : Fin (n+m) => z.val < n ∨ z = B
  let Q := fun z : Fin (n+m) => n ≤ z.val ∨ z = A
  have pold (i : Fin n) : P (i.castAdd m) := .inl i.isLt
  have qnew (j : Fin m) : Q (j.natAdd n) := .inl (Nat.le_add_right _ _)
  have pnew (j : Fin m) : P (j.natAdd n) ↔ j=x := by simp [P,B]
  have qold (i : Fin n) : Q (i.castAdd m) ↔ i=b := by simp [Q,A]
  have sep (u v : Fin (n+m)) (nu : ¬P u) (pv : P v) (e : F.adj u v=true) :
      v=A ∨ v=B := by
    revert nu pv e
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) v <;>
      simp [F,adj,rel,pold,pnew,A,B,cross,diff] <;> grind
  have inv (u v) (ua : u ≠ A) (ub : u ≠ B) (va : v ≠ A) (vb : v ≠ B)
      (e : F.adj u v=true) : P u ↔ P v := by
    constructor
    · intro pu; by_contra nv
      exact (sep v u nv pu ((F.adj_comm _ _).trans e)).elim ua ub
    · intro pv; by_contra nu
      exact (sep u v nu pv e).elim va vb
  let f : Fin (n+m) → Fin (n+1) := Fin.addCases Fin.succ (fun _ => 0)
  let g : Fin (n+m) → Fin (m+1) := Fin.addCases (fun _ => 0) Fin.succ
  have pull {k : ℕ} {R : Fin k → Fin k → Bool} (ir : ∀ i, R i i=false)
      (free : ∀ i j, ∃ v : Fin k, v ≠ i ∧ v ≠ j) (rob : EdgeSum.Robust R)
      (s) (h : F.minorTest R s=true) :
      (∃ bags,(K.parallelPath a b).minorTest R bags=true) ∨
      (∃ bags,(H.subdivide x y).minorTest R bags=true) := by
    rcases EdgeSum.split_minor h free rob A B P inv with left|right
    · left
      apply EdgeSum.project h ir A B P (pold b) (.inr rfl) f _ _ _ sep left
      · intro u v
        refine Fin.addCases (fun i => ?_) (fun i => ?_) u <;>
          refine Fin.addCases (fun j => ?_) (fun j => ?_) v <;>
          simp [pold,pnew,f] <;> grind
      · simp [f,A,B,parallelPath,incident,pairRow]
      · intro u v
        refine Fin.addCases (fun i => ?_) (fun i => ?_) u <;>
          refine Fin.addCases (fun j => ?_) (fun j => ?_) v <;>
          simp [pold,pnew,f,F,adj,rel,cross,parallelPath,incident,pairRow] <;> grind [Graph.adj_self]
    · right
      apply EdgeSum.project h ir A B Q (.inr rfl) (qnew x) g
      · intro u v
        refine Fin.addCases (fun i => ?_) (fun i => ?_) u <;>
          refine Fin.addCases (fun j => ?_) (fun j => ?_) v <;>
          simp [qnew,qold,g] <;> grind
      · simp [g,A,B,subdivide,incident,pairRow]
      · intro u v
        refine Fin.addCases (fun i => ?_) (fun i => ?_) u <;>
          refine Fin.addCases (fun j => ?_) (fun j => ?_) v <;>
          simp [qnew,qold,g,F,adj,rel,cross,subdivide,incident,pairRow] <;> grind [Graph.adj_self]
      · intro u v
        refine Fin.addCases (fun i => ?_) (fun i => ?_) u <;>
          refine Fin.addCases (fun j => ?_) (fun j => ?_) v <;>
          simp [F,adj,rel,qnew,qold,A,B,cross,diff] <;> grind
      · intro i u hu nu
        exact right i u hu (.inl (Nat.lt_of_not_ge (fun ge => nu (.inl ge))))
  have pp := subdivide_planar hp xy
  exact ⟨fun ⟨s,h⟩ => (pull (by decide) (by decide) (by unfold EdgeSum.Robust; decide) s h).elim gp.1 pp.1,
    fun ⟨s,h⟩ => (pull (by decide) (by decide) (by unfold EdgeSum.Robust; decide) s h).elim gp.2 pp.2⟩

private theorem one (j : Fin m) :
    ((List.finRange m).filter (fun u => u == j)).length = 1 := by
  have pp : ((List.finRange m).filter (fun u => u == j)).Perm [j] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
    intro t
    simp [List.mem_finRange]
  exact pp.length_eq

private theorem count {a b : Fin n} (ab : a ≠ b) (x y : Fin m) (i : Fin n) :
    ((List.finRange m).filter (cross a b x y i)).length = (pairRow a b i).toNat := by
  unfold cross
  by_cases ia : i=a
  · subst i
    simp [pairRow,beq_eq_false_iff_ne.mpr ab,one]
  by_cases ib : i=b
  · subst i
    simp [pairRow,beq_eq_false_iff_ne.mpr ab.symm,one]
  simp [pairRow,beq_eq_false_iff_ne.mpr ia,beq_eq_false_iff_ne.mpr ib]

private theorem left (K : Graph n) (H : Graph m) {a b : Fin n} (x y : Fin m) (ab : a ≠ b)
    (i : Fin n) :
    (build K H a b x y).degree (i.castAdd m)=(K.parallelPath a b).degree i.succ := by
  rw [parallelPath_old_degree,degree,union_range n m]
  simp [List.filter_append,List.filter_map,Function.comp_def,adj,rel,degree,count ab]

private theorem right (K : Graph n) (H : Graph m) (a b : Fin n) {x y : Fin m}
    (xy : H.adj x y = true) (j : Fin m) :
    (build K H a b x y).degree (j.natAdd n)=H.degree j := by
  have ne : x ≠ y := by rintro rfl; simp at xy
  have swap : (fun i => cross a b x y i j) = cross x y a b j := by
    funext t; simp only [cross,Bool.and_comm]
  rw [←subdivide_old_degree xy j,subdivide,degree_adjoin_succ,degree,union_range n m]
  simp [List.filter_append,List.filter_map,Function.comp_def,adj,rel,degree,swap,count ne,Nat.add_comm]

private theorem splice_lists {d e : List ℕ} (g : Planaric (2::d)) (a : Planaric e)
    (pos : ∃ t ∈ e, 0 < t) : Planaric (d++e) := by
  obtain ⟨G,rg,gp⟩ := g
  obtain ⟨H,rh,hp⟩ := a
  obtain ⟨t,ht,pt⟩ := pos
  obtain ⟨idx,lt,E⟩ := List.getElem_of_mem ht
  let x : Fin e.length := ⟨idx,lt⟩
  have hx : 0 < H.degree x := by rw [rh x]; exact E ▸ pt
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp hx
  have xy := (List.mem_filter.mp hy).2
  let K := G.restrict Fin.succ
  obtain ⟨a,b,ab,eq⟩ := degree_two_root (G:=G) (rg 0)
  have eq' : G = K.parallelPath a b := eq
  have kp : (K.parallelPath a b).Planar := eq' ▸ gp
  have f := planaric_profile (planar kp hp xy)
  have row : List.ofFn (build K H a b x y).degree=d++e := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.getElem_ofFn]
      by_cases h : i<d.length
      · rw [List.getElem_append_left h]
        have l := left K H x y ab ⟨i,h⟩
        rw [←eq'] at l
        exact l.trans (rg _)
      · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
        let j : Fin e.length := ⟨i-d.length,by simp at hi; omega⟩
        have same : (j.natAdd d.length).val=i := by dsimp [j]; omega
        have eqf : (⟨i,by simpa using hi⟩ : Fin (d.length+e.length))=j.natAdd d.length := Fin.ext same.symm
        rw [eqf,right K H a b xy]
        exact rh j
  rwa [row] at f

end Splice

/-- Delete the distinguished two and insert a planar realization of
the full second list in its place, preserving every other degree. -/
theorem splice {m j : Multiset ℕ} (g : MPlan (2 ::ₘ m)) (a : MPlan j)
    (pos : ∃ i ∈ j, 0 < i) : MPlan (m+j) := by
  obtain ⟨e,rfl,ea⟩ := a
  have pl := Splice.splice_lists g.head ea (by simpa using pos)
  exact ⟨_,by rw [←Multiset.coe_add,Multiset.coe_toList],pl⟩

#print axioms splice

end HalfBound.Strict

