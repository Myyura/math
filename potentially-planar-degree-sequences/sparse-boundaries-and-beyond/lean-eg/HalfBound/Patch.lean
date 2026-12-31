import HalfBound.Shared
import HalfBound.Stack
import PlanarDegreeSequences.EdgePatch
import SparseBoundary.GraphPairInsertion

namespace HalfBound
open SparseBoundary SparseBoundary.Graph

/-- Extension along one specified edge. Every other old edge survives.
Degrees of the additional vertices are compared as multisets. -/
structure Patch {n : ℕ} (G : Graph n) (u v : Fin n) (k : ℕ) (d : Multiset ℕ) where
  n' : ℕ
  H : Graph n'
  f : Fin n → Fin n'
  inj : Function.Injective f
  keep : ∀ i j, G.adj i j = true →
    ¬ ((i=u ∧ j=v) ∨ (i=v ∧ j=u)) → H.adj (f i) (f j) = true
  deg : ∀ i, H.degree (f i) = G.degree i + (if i=u ∨ i=v then k else 0)
  plane : H.Planar
  extra : Finset.univ.val.map H.degree = Finset.univ.val.map (H.degree ∘ f) + d


open PlanarDegreeSequences.EdgePatch

variable {n k : ℕ} {G : Graph n} {u v : Fin n} {d : Multiset ℕ}

theorem map_succ (g : Fin (n+1) → ℕ) :
    Finset.univ.val.map g = g 0 ::ₘ Finset.univ.val.map (g ∘ Fin.succ) := by
  rw [Fin.univ_succ]
  simp [Function.comp_def]

private theorem patch_nil (hp : G.Planar) :
    Nonempty (Patch G u v 0 0) := by
  exact ⟨⟨n, G, id, Function.injective_id, fun _ _ e _ => e, by simp, hp, by simp⟩⟩

private theorem patch_diamond (hp : G.Planar) (he : G.adj u v=true) :
    Nonempty (Patch G u v 1 (3 ::ₘ 3 ::ₘ 0)) := by
  have hd := diamond_degrees he
  refine ⟨⟨n+2, G.diamond u v, fun i => i.succ.succ,
    (Fin.succ_injective _).comp (Fin.succ_injective _), ?_, ?_, diamond_planar hp he, ?_⟩⟩
  · intro i j h hne
    simp [diamond,subdivide,adjoin_adj,incident,erase_adj,eraseRel,h]; grind
  · intro i
    rw [hd.2.2,parallelPath_old_degree]
    by_cases h : i=u ∨ i=v <;> simp [pairRow,Bool.toNat,h]
  · rw [map_succ, map_succ]
    simp only [Function.comp_apply, hd.1, hd.2.1, Multiset.add_cons, add_zero]

private theorem patch_prepend_two (he : G.adj u v=true)
    (p : Patch (G.parallelPath u v) u.succ v.succ k d) :
    Nonempty (Patch G u v (k+1) (2 ::ₘ d)) := by
  refine ⟨⟨p.n',p.H, p.f ∘ Fin.succ, p.inj.comp (Fin.succ_injective _), ?_, ?_, p.plane, ?_⟩⟩
  · intro i j h hne
    exact p.keep i.succ j.succ (by simpa [parallelPath,incident] using h) (by simpa using hne)
  · intro i
    simp only [Function.comp_apply, p.deg, Fin.succ_inj, parallelPath_old_degree]
    by_cases h : i=u ∨ i=v <;> simp [pairRow,Bool.toNat,h]; grind
  · rw [p.extra, map_succ]
    simp only [Function.comp_apply,p.deg,parallelPath_new_degree he, Ne.symm (Fin.succ_ne_zero _),
      or_self,ite_false, Nat.add_zero, Multiset.cons_add, Multiset.add_cons]

private theorem patch_prepend_pair (he : G.adj u v=true)
    (p : Patch (twins G u v true) u.succ.succ v.succ.succ k d) :
    Nonempty (Patch G u v (k+2) (3 ::ₘ 3 ::ₘ d)) := by
  refine ⟨⟨p.n',p.H, fun i => p.f i.succ.succ,
    p.inj.comp ((Fin.succ_injective _).comp (Fin.succ_injective _)), ?_, ?_, p.plane, ?_⟩⟩
  · intro i j h hne
    exact p.keep i.succ.succ j.succ.succ
      (by simpa [twins,parallelPath,incident] using h) (by simpa using hne)
  · intro i
    simp only [p.deg, Fin.succ_inj, twins_old]
    by_cases h : i=u ∨ i=v <;> simp [pairRow,Bool.toNat,h]; grind
  · have hd := twins_new he true
    rw [p.extra, map_succ, map_succ]
    simp only [Function.comp_apply,p.deg,hd.1,hd.2,Fin.succ_inj, Ne.symm (Fin.succ_ne_zero _),
      or_self,ite_false,Nat.add_zero, Multiset.cons_add, Multiset.add_cons]
    rfl

private theorem patch_ordinary (hp : G.Planar) (he : G.adj u v=true)
    (p t : ℕ) (b : Bool) :
    Nonempty (Patch G u v (2*p+b.toNat+t)
      (Multiset.replicate (2*(p+b.toNat)) 3 + Multiset.replicate t 2)) := by
  induction p generalizing n with
  | zero =>
    induction t generalizing n with
    | zero =>
      cases b
      · simpa using patch_nil (u:=u) (v:=v) hp
      · simpa [Multiset.replicate_succ] using patch_diamond hp he
    | succ t ih =>
      obtain ⟨w⟩ := ih (parallelPath_planar hp he)
        (u:=u.succ) (v:=v.succ) (by simpa [parallelPath,incident] using he)
      rw [Multiset.replicate_succ,Multiset.add_cons]
      exact patch_prepend_two he w
  | succ p ih =>
    obtain ⟨w⟩ := ih (twins_planar hp he true) (u:=u.succ.succ) (v:=v.succ.succ)
      (by simpa [twins,parallelPath,incident] using he)
    rw [show 2*(p+1)+b.toNat+t=2*p+b.toNat+t+2 by omega,
      show 2*(p+1+b.toNat)=2*(p+b.toNat)+2 by omega]
    simp only [Multiset.replicate_succ,Multiset.cons_add]
    exact patch_prepend_pair he w

/- An open strip contains m finished fours and one degree-three tip.
The first extra two is already in place. This keeps every stacking
step within the degree-three corner theorem. -/
private structure Strip (G : Graph n) (u v : Fin n) (m : ℕ) where
  N : ℕ
  H : Graph N
  f : Fin n → Fin N
  x : Fin N
  inj : Function.Injective f
  fresh : ∀ i, f i ≠ x
  keep : ∀ i j, G.adj i j=true → H.adj (f i) (f j)=true
  left : H.adj (f u) x=true
  right : H.adj (f v) x=true
  lim : ∃ z, ∀ i, H.adj x i=true → i=f u ∨ i=f v ∨ i=z
  deg : ∀ i, H.degree (f i) = G.degree i +
    (if i=u ∨ i=v then m+1 else 0) + (if i=u then 1 else 0)
  tip : H.degree x=3
  plane : H.Planar
  extra : ∀ g : Fin N → ℕ,
    (∀ y, y ≠ f u → y ≠ f v → y ≠ x → g y = H.degree y) →
    Finset.univ.val.map g = g x ::ₘ 2 ::ₘ
      (Multiset.replicate m 4 + Finset.univ.val.map (g ∘ f))

private theorem start_strip (hp : G.Planar) (he : G.adj u v=true) :
    Nonempty (Strip G u v 0) := by
  let X : Fin (n+1) := 0
  have hx : (G.parallelPath u v).adj u.succ X = true := by
    simp [parallelPath,incident,pairRow,X]
  let H := (G.parallelPath u v).parallelPath u.succ X
  refine ⟨⟨n+2,H,fun i => i.succ.succ,X.succ,
    (Fin.succ_injective _).comp (Fin.succ_injective _), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    parallelPath_planar (parallelPath_planar hp he) hx, ?_⟩⟩
  · intro i; exact (Fin.succ_injective _).ne (Fin.succ_ne_zero _)
  · intro i j h; simpa [H,parallelPath,incident] using h
  · simpa only [H,parallelPath,adjoin_adj,incident,Fin.cases_succ] using hx
  · simp only [H,X,parallelPath,adjoin_adj,incident,Fin.cases_succ,Fin.cases_zero,pairRow,beq_self_eq_true,Bool.or_true]
  · refine ⟨0,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · refine Fin.cases ?_ (fun z => ?_) j
      · simp [X]
      · simp only [H,X,parallelPath,adjoin_adj,incident,Fin.cases_succ,Fin.cases_zero,pairRow,Bool.or_eq_true,beq_iff_eq,Fin.succ_inj]; grind
  · intro i
    simp [H,X,parallelPath_old_degree,pairRow,Fin.succ_ne_zero,Bool.toNat]
  · simp [H,parallelPath_old_degree,show (G.parallelPath u v).degree X = 2 from
       parallelPath_new_degree he,pairRow]
  · intro g same
    have z : g 0 = 2 := (same _ (Ne.symm (Fin.succ_ne_zero _))
      (Ne.symm (Fin.succ_ne_zero _)) (Ne.symm (Fin.succ_ne_zero _))).trans
      (parallelPath_new_degree hx)
    rw [map_succ, map_succ, z, Multiset.replicate_zero,zero_add]
    exact Multiset.cons_swap .. 

private theorem extend_strip {m : ℕ} (he : G.adj u v=true) (r : Strip G u v m) :
    Nonempty (Strip G u v (m+1)) := by
  let A := r.f u
  let B := r.f v
  let H := adjoinRow (triple A B r.x) r.H
  have e := r.keep u v he
  refine ⟨⟨r.N+1,H,fun i => (r.f i).succ,0,(Fin.succ_injective _).comp r.inj,
    ?_, ?_, ?_, ?_, ?_, ?_, stack_new e r.left r.right,
    stack_planar r.plane e r.left r.right r.lim, ?_⟩⟩
  · exact fun i => Fin.succ_ne_zero _
  · intro i j h; simpa [H,incident] using r.keep i j h
  · simp [H,A,incident,triple,pairRow]
  · simp [H,B,incident,triple,pairRow]
  · refine ⟨r.x.succ,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [H,A,B,incident,triple,pairRow,or_assoc]
  · intro i
    simp [H,A,B,stack_old,r.deg,triple,pairRow,r.inj.eq_iff,r.fresh i,Bool.toNat]
    split <;> split <;> omega
  · intro g same
    have old : ∀ y, y ≠ r.f u → y ≠ r.f v → y ≠ r.x →
        (g ∘ Fin.succ) y = r.H.degree y := by
      intro y a b c
      rw [Function.comp_apply,same _ (by simpa using a) (by simpa using b) (Fin.succ_ne_zero _)]
      simp [H,A,B,stack_old,triple,pairRow,a,b,c]
    have x4 : (g ∘ Fin.succ) r.x = 4 := by
      rw [Function.comp_apply,same _
        (by simpa using Ne.symm (r.fresh u)) (by simpa using Ne.symm (r.fresh v))
        (Fin.succ_ne_zero _)]
      simp [H,stack_old,r.tip,triple]
    rw [map_succ,r.extra _ old,x4, Multiset.replicate_succ,Multiset.cons_add]
    exact congrArg (Multiset.cons (g 0)) (Multiset.cons_swap ..)

private theorem make_strip (hp : G.Planar) (he : G.adj u v=true) (m : ℕ) :
    Nonempty (Strip G u v m) := by
  induction m with
  | zero => exact start_strip hp he
  | succ m ih => exact extend_strip he (Classical.choice ih)

private theorem close_strip {m : ℕ} (he : G.adj u v=true) (r : Strip G u v m)
    (p : Patch (r.H.parallelPath (r.f v) r.x) (r.f u).succ (r.f v).succ k d) :
    Nonempty (Patch G u v (m+2+k)
      (d + Multiset.replicate (m+1) 4 + Multiset.replicate 2 2)) := by
  refine ⟨⟨p.n',p.H, fun i => p.f (r.f i).succ,
    p.inj.comp ((Fin.succ_injective _).comp r.inj), ?_, ?_, p.plane, ?_⟩⟩
  · intro i j h hne
    exact p.keep (r.f i).succ (r.f j).succ
      (by simpa [parallelPath,incident] using r.keep i j h)
      (by simpa [r.inj.eq_iff] using hne)
  · intro i
    have ne : u ≠ v := by rintro rfl; simp at he
    simp only [p.deg, Fin.succ_inj, r.inj.eq_iff, parallelPath_old_degree, r.deg]
    simp [pairRow,Bool.toNat,r.inj.eq_iff,r.fresh]
    grind
  · let g := (p.H.degree ∘ p.f) ∘ Fin.succ
    have same : ∀ y, y ≠ r.f u → y ≠ r.f v → y ≠ r.x → g y = r.H.degree y := by
      intro y a b c
      simp [g,p.deg,parallelPath_old_degree,pairRow,a,b,c]
    have x4 : g r.x = 4 := by
      simp [g,p.deg,parallelPath_old_degree,pairRow,Ne.symm (r.fresh u),
        Ne.symm (r.fresh v),r.tip]
    have z : (p.H.degree ∘ p.f) 0 = 2 := by
      simp [p.deg,Ne.symm (Fin.succ_ne_zero _),parallelPath_new_degree r.right]
    rw [p.extra,map_succ,z,r.extra g same,x4]
    change 2 ::ₘ 4 ::ₘ 2 ::ₘ (Multiset.replicate m 4 +
      Finset.univ.val.map (g ∘ r.f)) + d = Finset.univ.val.map (g ∘ r.f) + _
    rw [Multiset.replicate_succ 4,Multiset.replicate_succ 2,Multiset.replicate_succ 2,
      Multiset.replicate_zero]
    simp only [← Multiset.singleton_add,add_zero]
    ac_rfl

/-- Local operations on a reserved edge. When four-targets have already
been paid by a strip in two faces, only the pair and two operations remain.
The cone contributions are placed separately by single-vertex sums. -/
theorem patch (hp : G.Planar) (he : G.adj u v = true) (q : Pay) (flag : Bool) :
    Nonempty (Patch G u v (q.units flag - (if flag then 0 else q.four) - q.cone)
      (Multiset.replicate q.threes 3 + Multiset.replicate (if flag then q.four else 0) 4 +
       Multiset.replicate (q.two+2*q.extra flag) 2)) := by
  by_cases yes : flag = true ∧ q.four ≠ 0
  · obtain ⟨r⟩ := make_strip hp he (q.four-1)
    have edge : (r.H.parallelPath (r.f v) r.x).adj (r.f u).succ (r.f v).succ=true :=
      by simpa [parallelPath,incident] using r.keep _ _ he
    obtain ⟨p⟩ := patch_ordinary (parallelPath_planar r.plane r.right) edge q.pair q.two q.single
    have bound := close_strip he r p
    have gain : q.units flag - (if flag then 0 else q.four) - q.cone =
        q.four-1+2+(2*q.pair + q.single.toNat + q.two) := by
      simp only [Pay.units,Pay.extra,ite_eq_left yes,ite_eq_left yes.1]
      omega
    rw [gain,ite_eq_left yes.1,Pay.extra,ite_eq_left yes,Nat.mul_one,Multiset.replicate_add]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q.four)] at bound
    unfold Pay.threes
    convert bound using 1
    ac_rfl
  · have gain : q.units flag - (if flag then 0 else q.four) - q.cone =
        2*q.pair+q.single.toNat+q.two := by
      simp only [Pay.units,Pay.extra,ite_eq_right yes]
      split <;> grind
    have x : (if flag then q.four else 0) = 0 := by split <;> grind
    rw [gain,x,Pay.extra,ite_eq_right yes,Nat.mul_zero,Nat.add_zero,
      Multiset.replicate_zero,add_zero]
    exact patch_ordinary hp he q.pair q.two q.single

end HalfBound
