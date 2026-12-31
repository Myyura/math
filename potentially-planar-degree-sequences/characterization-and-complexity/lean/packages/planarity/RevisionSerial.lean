import RevisionTriangulate

/-! The reverse identification uses the actual insertion order. It is
transported through an arbitrary graph copy, preserving every adjacency
and the planar embedding. -/
namespace Recognition.RevisionClique
open SparseBoundary SourceMap SourceBridge ThreeTreeClass

variable {n k : Nat} {G : Graph n} {M : Mesh} {f : Face} {x : Nat}

/-- The corners are a clique, even if a later insertion consumes the face. -/
def Clique (M : Mesh) (f : Face) :=
  (f.a ≠ f.b ∧ f.b ≠ f.c ∧ f.a ≠ f.c) ∧
    ∀ a b, f.hit a → f.hit b → a ≠ b → b ∈ M.neighbors a

private theorem face_clique (s : Stacked M) (h : M.face f) : Clique M f :=
  ⟨(regular s).distinct f h,fun _ _ a b ne => corner_edge s h a b ne⟩

private theorem keep_clique (h : Clique M f) (v : ∀ u, f.hit u → M.vertex u)
    (fresh : ¬M.vertex x) {g : Face} : Clique (stack M g x) f :=
  ⟨h.1,fun a b ha hb ne => (old_edge fresh (v a ha) (v b hb)).mpr (h.2 a b ha hb ne)⟩

private structure Serial (M : Mesh) (k : Nat) (lab : Nat → Nat) : Prop where
  size : 4 ≤ k
  unique : ∀ i j, i < k → j < k → lab i = lab j → i = j
  all : ∀ v, M.vertex v ↔ ∃ i < k, lab i = v
  start : ∀ i j, i < 3 → j < 3 → i ≠ j → lab j ∈ M.neighbors (lab i)
  step : ∀ i, 3 ≤ i → i < k → ∃ f, Clique M f ∧
    (∀ u, f.hit u → ∃ j < i, lab j = u) ∧
    ∀ j, j < i → (lab j ∈ M.neighbors (lab i) ↔ f.hit (lab j))

private theorem serial (s : Stacked M) : ∃ k lab, Serial M k lab := by
  induction s with
  | tetra =>
    refine ⟨4,id,by decide,fun _ _ _ _ e => e,by simp [tetra],?_,?_⟩
    · intro i j a b ne
      simp [tetra,show i<4 by omega,show j<4 by omega,Ne.symm ne]
    · intro i a b
      have : i = 3 := by omega
      subst i
      refine ⟨⟨0,1,2⟩,face_clique .tetra (by simp [tetra]),?_,?_⟩
      · intro v h
        simp [Face.hit] at h
        exact ⟨v,by omega,rfl⟩
      · intro j hj; simp [tetra,Face.hit]; omega
  | @insert M f x sm hf hx ih =>
    obtain ⟨k,l,b⟩ := ih
    let lab (i : Nat) := if i=k then x else l i
    have sz := b.size
    have old (i : Nat) (hi : i < k) : lab i = l i := by simp [lab,hi.ne]
    have seen (i : Nat) (hi : i < k) := (b.all _).mpr ⟨i,hi,rfl⟩
    have ne (i : Nat) (hi : i < k) : l i ≠ x := fun h => hx (h ▸ seen _ hi)
    refine ⟨k+1,lab,by omega,?_,?_,?_,?_⟩
    · intro i j hi hj eq
      unfold lab at eq
      split_ifs at eq
      · omega
      · exact False.elim (ne j (by omega) eq.symm)
      · exact False.elim (ne i (by omega) eq)
      · exact b.unique _ _ (by omega) (by omega) eq
    · intro v
      change v=x ∨ M.vertex v ↔ _
      rw [b.all]
      constructor
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact ⟨k,by omega,by simp [lab]⟩
        · exact ⟨i,by omega,old _ hi⟩
      · rintro ⟨i,hi,rfl⟩
        by_cases e : i=k
        · exact .inl (by simp [lab,e])
        · exact .inr ⟨i,by omega,(old i (by omega)).symm⟩
    · intro i j hi hj neq
      rw [old i (by omega),old j (by omega)]
      exact (old_edge hx (seen _ (by omega)) (seen _ (by omega))).mpr (b.start _ _ hi hj neq)
    · intro i hi hi'
      by_cases e : i=k
      · subst i
        have vf := (regular sm).corner f hf
        refine ⟨f,keep_clique (face_clique sm hf) vf hx,?_,?_⟩
        · intro u hu
          obtain ⟨j,hj,e⟩ := (b.all _).mp (vf _ hu)
          exact ⟨j,hj,(old j hj).trans e⟩
        · intro j hj
          rw [show lab k = x by simp [lab]]
          simp [stack,Face.hit]
      obtain ⟨g,cl,prior,p⟩ := b.step i hi (by omega)
      have vg (u) (hu : g.hit u) : M.vertex u := by
        obtain ⟨j,hj,e⟩ := prior _ hu
        exact (b.all _).mpr ⟨j,by omega,e⟩
      refine ⟨g,keep_clique cl vg hx,?_,?_⟩
      · intro u hu
        obtain ⟨j,hj,e⟩ := prior u hu
        exact ⟨j,hj,(old _ (by omega)).trans e⟩
      · intro j hj
        rw [old i (by omega),old j (by omega),old_edge hx (seen _ (by omega)) (seen _ (by omega))]
        exact p j hj

private theorem as_order {l : Nat → Nat} (s : Serial M n l) (c : Copy G M) :
    ThreeTree G := by
  let a : Fin n → {v // M.vertex v} := fun i => ⟨l i.val,(s.all _).mpr ⟨i.val,i.isLt,rfl⟩⟩
  have inj : Function.Injective a := fun i j e => Fin.ext
    (s.unique _ _ i.isLt j.isLt (congrArg Subtype.val e))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective (c.name.symm ∘ a)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨c.name.symm.injective.comp inj,rfl⟩)
  have name (i : Fin n) : (c.name (σ i)).val = l i.val := by
    change (c.name (c.name.symm (a i))).val = _
    rw [c.name.apply_symm_apply]
  have edges (i j : Fin n) : G.adj (σ i) (σ j) = true ↔ l j.val ∈ M.neighbors (l i.val) := by
    rw [c.edge,name,name]
  have sz := s.size
  refine ⟨by omega,σ,fun i j hi hj ne => (edges i j).mpr (s.start _ _ hi hj (by omega)),?_⟩
  intro i hi
  obtain ⟨f,cl,v,p⟩ := s.step i.val hi i.isLt
  have hit (j : Fin n) : j ∈ Prior G σ i ↔ j < i ∧ f.hit (l j.val) := by
    rw [prior_mem,edges]
    exact and_congr_right fun h => p _ h
  change (Prior G σ i).length = 3 ∧ _
  constructor
  · have perm : ((Prior G σ i).map (fun j => l j.val)).Perm [f.a,f.b,f.c] := by
      have nd : (Prior G σ i).Nodup := (List.nodup_finRange n).filter _
      apply (List.perm_ext_iff_of_nodup (nd.map (fun u v e =>
        Fin.ext (s.unique _ _ u.isLt v.isLt e))) (by simp [cl.1.1,cl.1.2.1,cl.1.2.2])).mpr
      intro u
      simp only [List.mem_map,hit,List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro ⟨j,⟨_,h⟩,rfl⟩; exact h
      · intro hu
        obtain ⟨j,hj,e⟩ := v u hu
        exact ⟨⟨j,by omega⟩,⟨hj,e.symm ▸ (show f.hit u from hu)⟩,e⟩
    simpa using perm.length_eq
  · intro u hu v hv ne
    exact (edges _ _).mpr (cl.2 _ _ ((hit u).mp hu).2 ((hit v).mp hv).2
      (fun e => ne (Fin.ext (s.unique _ _ u.isLt v.isLt e))))

theorem tree (s : Stacked M) (c : Copy G M) : ThreeTree G := by
  obtain ⟨k,l,o⟩ := serial s
  let a : Fin k → {v // M.vertex v} := fun i => ⟨l i.val,(o.all _).mpr ⟨i.val,i.isLt,rfl⟩⟩
  have bij : Function.Bijective a := by
    refine ⟨fun i j e => Fin.ext (o.unique _ _ i.isLt j.isLt (congrArg Subtype.val e)),?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨i,hi,e⟩ := (o.all _).mp hv
    exact ⟨⟨i,hi⟩,Subtype.ext e⟩
  have eq : k=n := by simpa using Fintype.card_congr ((Equiv.ofBijective a bij).trans c.name.symm)
  subst k
  exact as_order o c

private theorem transport {d : List Nat} (A : Layers.Model d) (s : StackedMap A.map)
    (l : d.length=n) (h : ∀ i j : Fin n, A.edge i.val j.val ↔ G.adj i j = true) : G.Planar := by
  subst n
  exact BipartiteMinor.stacked_planar _ s G h

private theorem bridge_planar (B : Bridge M) (e : B.V ≃ Fin n)
    (same : ∀ i j, G.adj (e i) (e j) = true ↔ B.map.adj i j) : G.Planar := by
  let ds := List.ofFn (fun i : Fin n => Rigidity.degree (M := B.map) B.enum (e.symm i))
  have len : ds.length = n := List.length_ofFn
  let R : Layers.Model ds := {
    V := B.V
    map := B.map
    vertices := B.enum
    label := fun a => (e a).val
    inj := fun _ _ h => e.injective (Fin.ext h)
    hits := by
      intro i; rw [len]
      constructor
      · intro h; exact ⟨e.symm ⟨i,h⟩,by simp⟩
      · rintro ⟨x,rfl⟩; exact (e x).isLt
    value := by
      intro x
      simp [ds] }
  have he (i j : Fin n) : R.edge i.val j.val ↔ G.adj i j = true := by
    constructor
    · rintro ⟨u,v,hu,hv,h⟩
      rw [← show e u = i from Fin.ext hu, ← show e v = j from Fin.ext hv]
      exact (same _ _).mpr h
    · intro h
      refine ⟨e.symm i,e.symm j,?_,?_,(same _ _).mp (by simpa using h)⟩
      · exact congrArg Fin.val (e.apply_symm_apply i)
      · exact congrArg Fin.val (e.apply_symm_apply j)
  exact transport R B.origin len he

theorem planar (s : Stacked M) (c : Copy G M) : G.Planar := by
  obtain ⟨B⟩ := stacked_bridge s
  let a : B.V → {v // M.vertex v} := fun x => ⟨B.label x,(B.hits _).mpr ⟨x,rfl⟩⟩
  have bij : Function.Bijective a := by
    refine ⟨fun _ _ e => B.inj (congrArg Subtype.val e),?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨x,hx⟩ := (B.hits _).mp hv
    exact ⟨x,Subtype.ext hx⟩
  apply bridge_planar B ((Equiv.ofBijective a bij).trans c.name.symm)
  intro i j
  rw [c.edge,B.edge]
  simp [a]

theorem characterization : KratochvilVaner := by
  intro n G h
  exact ⟨fun p => triangulate G h p.1 p.2,fun ⟨_,s,⟨c⟩⟩ => ⟨planar s c,tree s c⟩⟩

#print axioms characterization
end Recognition.RevisionClique
