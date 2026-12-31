import Triangulation.SourceBridge
import RevisionSeparated
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! Parallel insertions in a labelled stacked triangulation. Each chosen
face receives a chain along its first edge. Intersecting faces are allowed,
so many insertions can charge the same old vertex. The new neighbourhoods
within one chain are unaffected by any of the other chains. -/
namespace Recognition.RevisionConstruction
open SourceMap SourceBridge

variable {α : Type}

def children (N : Mesh) (f : Face) (v : Nat) :=
  N.face ⟨f.a,f.b,v⟩ ∧ N.face ⟨f.a,f.c,v⟩ ∧ N.face ⟨f.b,f.c,v⟩

structure Batch (M N : Mesh) (f : α → Face) (xs : α → List Nat) (t : Finset α) : Prop where
  stacked : Stacked N
  vertices : ∀ v, N.vertex v ↔ M.vertex v ∨ ∃ i ∈ t, v ∈ xs i
  degree : ∀ v, M.vertex v → (N.neighbors v).length =
    (M.neighbors v).length + ∑ i ∈ t, increment (f i) (xs i) v
  born : ∀ i ∈ t, ∃ T : Mesh, ∀ x ∈ xs i, N.neighbors x = (chain T (f i) (xs i)).neighbors x
  unused : ∀ i ∉ t, N.face (f i)
  child : ∀ i ∈ t, ∀ x, xs i = [x] → children N (f i) x

private theorem save_face (M : Mesh) (f g : Face) (xs : List Nat)
    (h : M.face g) (ne : g ≠ f) (out : g.c ∉ xs) : (chain M f xs).face g := by
  induction xs generalizing M f with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at out
    exact ih _ _ (.inl ⟨h,ne⟩) (fun e => out.1 (congrArg Face.c e)) out.2

private theorem save_new (M : Mesh) (f : Face) (xs : List Nat) (v : Nat)
    (old : v ∉ xs) (hit : ¬ f.hit v) : (chain M f xs).neighbors v = M.neighbors v := by
  induction xs generalizing M f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at old
    rw [chain, ih _ _ old.2 (by simp [Face.hit] at hit ⊢; tauto)]
    simp [stack,old.1,hit]

theorem batch (M : Mesh) (hm : Stacked M) (f : α → Face) (xs : α → List Nat)
    (faces : ∀ i, M.face (f i)) (inj : Function.Injective f)
    (fresh : ∀ i, ∀ x ∈ xs i, ¬ M.vertex x)
    (nd : ∀ i, (xs i).Nodup)
    (disj : ∀ i j, i ≠ j → ∀ x ∈ xs i, x ∉ xs j)
    (t : Finset α) : ∃ N, Batch M N f xs t := by
  classical
  have hit (i v) (h : (f i).hit v) : M.vertex v := (regular hm).corner _ (faces i) v h
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨M,hm,by simp,by simp,by simp,fun i _ => faces i,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨N,b⟩ := ih
    have notin (v) (hv : M.vertex v) : v ∉ xs i := fun h => fresh i _ h hv
    have unused (x) (hx : x ∈ xs i) : ¬ N.vertex x := by
      rw [b.vertices]; rintro (hv|⟨j,hj,hxj⟩)
      · exact fresh i x hx hv
      · exact disj i j (fun e => hi (e.symm ▸ hj)) x hx hxj
    refine ⟨chain N (f i) (xs i), chain_stacked _ _ _ b.stacked (b.unused i hi) unused (nd i),
      ?_,?_,?_,?_,?_⟩
    · intro v
      simp only [chain_vertices, b.vertices, Finset.mem_insert]
      grind
    · intro v hv
      rw [chain_old_degree _ _ _ _ (notin v hv), b.degree _ hv, Finset.sum_insert hi]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨N,fun _ _ => rfl⟩
      obtain ⟨T,hT⟩ := b.born j hj
      refine ⟨T,fun x hx => ?_⟩
      rw [save_new _ _ _ x (disj j i (fun e => hi (e ▸ hj)) x hx)
        (fun H => fresh j _ hx (hit i _ H)), hT _ hx]
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      exact save_face _ _ _ _ (b.unused j hj.2) (fun e => hj.1 (inj e))
        (notin _ (hit j _ (.inr (.inr rfl))))
    · intro j hj v hv
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [hv]
        exact ⟨.inr (.inl rfl),.inr (.inr (.inl rfl)),.inr (.inr (.inr rfl))⟩
      have h : v ∈ xs j := by simp [hv]
      have ne : v ∉ xs i := disj j i (fun e => hi (e ▸ hj)) _ h
      have nv : v ≠ (f i).c := fun e => fresh j _ h (hit i v (.inr (.inr e)))
      obtain ⟨u,w,z⟩ := b.child j hj v hv
      exact ⟨save_face _ _ _ _ u (fun e => nv (congrArg Face.c e)) ne,
        save_face _ _ _ _ w (fun e => nv (congrArg Face.c e)) ne,
        save_face _ _ _ _ z (fun e => nv (congrArg Face.c e)) ne⟩

abbrev once (x : α → Nat) (i : α) := [x i]

theorem single [Fintype α] (M : Mesh) (hm : Stacked M) (f : α → Face) (x : α → Nat)
    (faces : ∀ i, M.face (f i)) (inj : Function.Injective f)
    (fresh : ∀ i, ¬ M.vertex (x i)) (nd : Function.Injective x) :
    ∃ N, Batch M N f (once x) Finset.univ := by
  apply batch M hm f _ faces inj
  · simpa [once] using fresh
  · simp [once]
  · intro i j ne
    simp [once,nd.ne ne]

theorem Batch.three [Fintype α] {M N f} {x : α → Nat}
    (b : Batch M N f (once x) Finset.univ) (i : α) : (N.neighbors (x i)).length = 3 := by
  obtain ⟨T,hT⟩ := b.born i (Finset.mem_univ i)
  rw [hT _ (by simp [once])]
  simp [chain,stack]

theorem Batch.fan [Fintype α] {M N f} {x : α → Nat}
    (b : Batch M N f (once x) Finset.univ) (i : α) : children N (f i) (x i) :=
  b.child i (Finset.mem_univ i) _ rfl

end Recognition.RevisionConstruction
