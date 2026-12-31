import RevisionClique

/-! Reading a 3-tree order in a planar graph. Vertices of the mesh are
named by their positions in the order. Thus each new vertex has three
earlier neighbours and any new adjacency is prescribed. -/
namespace Recognition.RevisionClique
open SparseBoundary SourceMap SourceBridge ThreeTreeClass

variable {n : Nat} (G : Graph n) (σ : Equiv.Perm (Fin n))

def Prior (i : Fin n) :=
  (List.finRange n).filter (fun j => decide (j < i) && G.adj (σ i) (σ j))

theorem prior_mem {i j : Fin n} :
    j ∈ Prior G σ i ↔ j < i ∧ G.adj (σ i) (σ j) = true := by simp [Prior]

def Ordered : Prop :=
  (∀ i j : Fin n, i.val < 3 → j.val < 3 → i ≠ j → G.adj (σ i) (σ j) = true) ∧
  ∀ i : Fin n, 3 ≤ i.val →
    (Prior G σ i).length = 3 ∧
      ∀ a ∈ Prior G σ i, ∀ b ∈ Prior G σ i, a ≠ b → G.adj (σ a) (σ b) = true

theorem prior_triangle (h : Ordered G σ) (i : Fin n) (hi : 3 ≤ i.val) :
    ∃ a b c : Fin n, a < b ∧ b < c ∧ c < i ∧
      G.adj (σ a) (σ b) = true ∧ G.adj (σ b) (σ c) = true ∧ G.adj (σ c) (σ a) = true ∧
      ∀ j : Fin n, j < i → (G.adj (σ i) (σ j) = true ↔ j=a ∨ j=b ∨ j=c) := by
  obtain ⟨len,p⟩ := h.2 i hi
  obtain ⟨a,b,c,e⟩ := List.length_eq_three.mp len
  have s : (Prior G σ i).Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
  rw [e] at s p
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false] at s
  have ab := s.1 b (.inl rfl)
  have bc := s.2.1 c rfl
  refine ⟨a,b,c,ab,bc,((prior_mem _ _).mp (by rw [e]; simp)).1,
    p _ (by simp) _ (by simp) ab.ne,p _ (by simp) _ (by simp) bc.ne,
    p _ (by simp) _ (by simp) (ab.trans bc).ne.symm,?_⟩
  intro j hj
  simpa [prior_mem,hj] using (show j ∈ Prior G σ i ↔ j=a ∨ j=b ∨ j=c by rw [e]; simp)

structure Prefix (k : Nat) (M : Mesh) : Prop where
  stacked : Stacked M
  vertices : ∀ v, M.vertex v ↔ v < k
  edge : ∀ i j : Fin n, i.val < k → j.val < k →
    (G.adj (σ i) (σ j) = true ↔ j.val ∈ M.neighbors i.val)

private theorem initial (h : Ordered G σ) : Prefix G σ 4 tetra := by
  have last (u v : Fin n) (hu : u.val = 3) (hv : v.val < 3) :
      G.adj (σ u) (σ v) = true := by
    obtain ⟨a,b,c,ab,bc,cu,_,_,_,p⟩ := prior_triangle G σ h u (by omega)
    exact (p v (by omega)).mpr (by omega)
  refine ⟨.tetra,fun _ => Iff.rfl,?_⟩
  intro i j hi hj
  simp only [tetra,ite_eq_left hi,List.mem_filter,List.mem_range,hj,true_and,bne_iff_ne,
    ne_eq,Fin.val_inj]
  constructor
  · rintro e rfl; simp at e
  intro ne
  by_cases a : i.val = 3
  · exact last i j a (by omega)
  by_cases b : j.val = 3
  · rw [G.adj_comm]; exact last j i b (by omega)
  exact h.1 _ _ (by omega) (by omega) (Ne.symm ne)

private def tri {α : Type} (x y z : α) (j : Fin 3) :=
  if j = 0 then x else if j = 1 then y else z

private theorem tri_inj {a b c : Fin n} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    Function.Injective (tri a b c) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [tri] at e ⊢ <;> omega

private theorem face_now {M : Mesh} (p : G.Planar) (i : Fin n) (F : Prefix G σ i.val M)
    {a b c : Fin n} (ab : a < b) (bc : b < c) (ci : c < i)
    (A : G.adj (σ a) (σ b) = true) (B : G.adj (σ b) (σ c) = true)
    (C : G.adj (σ c) (σ a) = true)
    (k : ∀ j : Fin n, j < i → (G.adj (σ i) (σ j) = true ↔ j=a ∨ j=b ∨ j=c)) :
    triple M a.val b.val c.val := by
  rcases saturated F.stacked (a := a.val) (b := b.val) (c := c.val) ab bc
    ((F.vertices _).mpr (by omega)) ((F.vertices _).mpr (by omega))
    ((F.vertices _).mpr ci) ((F.edge _ _ (by omega) (by omega)).mp A)
    ((F.edge _ _ (by omega) (by omega)).mp B) ((F.edge _ _ (by omega) (by omega)).mp C)
      with good | ⟨y,z,ne,u,v⟩
  · exact good
  have yl := (F.vertices _).mp u.1
  have zl := (F.vertices _).mp v.1
  let Y : Fin n := ⟨y,by omega⟩
  let Z : Fin n := ⟨z,by omega⟩
  have e (j : Fin n) (hj : j=a ∨ j=b ∨ j=c) :
      G.adj (σ j) (σ Y) = true ∧ G.adj (σ j) (σ Z) = true ∧ G.adj (σ j) (σ i) = true := by
    have ji : j < i := by omega
    refine ⟨(F.edge _ _ ji yl).mpr ?_,(F.edge _ _ ji zl).mpr ?_,?_⟩
    · rcases hj with rfl|rfl|rfl
      · exact u.2.1
      · exact u.2.2.1
      · exact u.2.2.2
    · rcases hj with rfl|rfl|rfl
      · exact v.2.1
      · exact v.2.2.1
      · exact v.2.2.2
    · rw [G.adj_comm]; exact (k j ji).mpr hj
  exfalso
  apply no_biclique G p (σ ∘ tri a b c) (σ ∘ tri Y Z i)
    (σ.injective.comp (tri_inj ab.ne bc.ne (ab.trans bc).ne))
    (σ.injective.comp (tri_inj (fun h => ne (congrArg Fin.val h)) (fun h => zl.ne (congrArg Fin.val h)) (fun h => yl.ne (congrArg Fin.val h))))
  intro j l
  obtain ⟨q,r,t⟩ := e (tri a b c j) (by simp only [tri]; split_ifs <;> simp)
  unfold Function.comp
  fin_cases l
  · exact q
  · exact r
  · exact t

private theorem grow {M : Mesh} (p : G.Planar) (h : Ordered G σ) (i : Fin n)
    (hi : 4 ≤ i.val) (F : Prefix G σ i.val M) : ∃ N, Prefix G σ (i.val+1) N := by
  obtain ⟨a,b,c,ab,bc,ci,A,B,C,k⟩ := prior_triangle G σ h i (by omega)
  obtain ⟨_,_,_,f,hf,fa,fb,fc⟩ := face_now G σ p i F ab bc ci A B C k
  have hx : ¬M.vertex i.val := by rw [F.vertices]; omega
  have new (v : Fin n) (hv : v < i) : G.adj (σ i) (σ v) = true ↔ f.hit v.val := by
    rw [k _ hv,three_cover f (i := a.val) (j := b.val) (k := c.val) (by omega) (by omega)
      (by omega) fa fb fc]
    simp only [Fin.val_inj]
  refine ⟨stack M f i.val,.insert F.stacked hf hx,?_,?_⟩
  · intro v; simp [stack,F.vertices]; omega
  intro u v hu hv
  by_cases e : u=i
  · subst u
    by_cases d : v=i
    · subst v
      have : ¬f.hit i.val := fun hit => hx ((regular F.stacked).corner _ hf _ hit)
      simpa [stack,Face.hit] using this
    · simpa [stack,Face.hit] using new v (by omega)
  by_cases d : v=i
  · subst v
    have ui : u.val < i.val := by omega
    have out : i.val ∉ M.neighbors u.val :=
      fun a => hx ((regular F.stacked).neighbor _ _ ((F.vertices _).mpr ui) a)
    rw [G.adj_comm,new _ ui]
    by_cases hit : f.hit u.val <;> simp [stack,ui.ne,hit,out]
  rw [old_edge hx ((F.vertices _).mpr (by omega)) ((F.vertices _).mpr (by omega))]
  exact F.edge _ _ (by omega) (by omega)

/-- Reconstruct the same graph, with all labels transported through the
given 3-tree order. -/
theorem triangulate (h : 4 ≤ n) (p : G.Planar) (t : ThreeTree G) :
    ∃ M : Mesh, Stacked M ∧ Nonempty (Copy G M) := by
  obtain ⟨_,σ,g,e⟩ := t
  have a : Ordered G σ := ⟨g,e⟩
  have build (k : Nat) (lo : 4 ≤ k) (up : k ≤ n) : ∃ M, Prefix G σ k M := by
    induction k, lo using Nat.le_induction with
    | base => exact ⟨_,initial G σ a⟩
    | succ k lk ih =>
      obtain ⟨M,H⟩ := ih (by omega)
      exact grow G σ p a ⟨k,up⟩ lk H
  obtain ⟨M,H⟩ := build n h le_rfl
  let labels : Fin n ≃ {v // M.vertex v} :=
    ⟨fun i => ⟨i.val,(H.vertices _).mpr i.isLt⟩,fun i => ⟨i.val,(H.vertices _).mp i.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  refine ⟨M,H.stacked,⟨σ.symm.trans labels,?_⟩⟩
  intro i j
  simpa [labels] using H.edge (σ.symm i) (σ.symm j) (by omega) (by omega)

end Recognition.RevisionClique
