import TargetLanguagesThreeTree
import Mathlib.Tactic.FinCases

/-! Why a planar 3-tree always stacks on a current face. In a stacked
mesh every face has at least one common neighbour of its corners. Once
the face has been used, it has two. A third common neighbour would
exhibit an actual K₃,₃ subgraph. -/
namespace Recognition.RevisionClique
open SparseBoundary SourceMap SourceBridge LeanPool.K5MinorFreeChoosability

variable {M : Mesh} {f : Face} {x a b c : Nat}

theorem old_edge (hx : ¬ M.vertex x) (ha : M.vertex a) (hb : M.vertex b) :
    b ∈ (stack M f x).neighbors a ↔ b ∈ M.neighbors a := by
  have ax : a ≠ x := fun e => hx (e ▸ ha)
  have bx : b ≠ x := fun e => hx (e ▸ hb)
  by_cases h : f.hit a <;> simp [stack,ax,h,bx]

theorem corner_edge (s : Stacked M) (hf : M.face f)
    (ha : f.hit a) (hb : f.hit b) (ne : a ≠ b) : b ∈ M.neighbors a := by
  obtain ⟨B⟩ := stacked_bridge s
  obtain ⟨u,rfl⟩ := (B.hits _).mp ((regular s).corner _ hf _ ha)
  obtain ⟨v,rfl⟩ := (B.hits _).mp ((regular s).corner _ hf _ hb)
  obtain ⟨z,hz,av,bv⟩ : ∃ z, f.hit z ∧ B.label u ≠ z ∧ B.label v ≠ z := by
    have := (regular s).distinct f hf
    by_cases h : B.label u = f.a ∨ B.label v = f.a
    · by_cases k : B.label u = f.b ∨ B.label v = f.b
      · exact ⟨f.c,.inr (.inr rfl),by omega,by omega⟩
      · exact ⟨f.b,.inr (.inl rfl),by omega,by omega⟩
    · exact ⟨f.a,.inl rfl,by omega,by omega⟩
  obtain ⟨w,rfl⟩ := (B.hits _).mp ((regular s).corner _ hf _ hz)
  exact (B.edge _ _).mp ⟨w,(B.face _ _ _).mpr ⟨ne,bv,av,_,hf,ha,hb,hz⟩⟩

def Common (M : Mesh) (a b c z : Nat) :=
  M.vertex z ∧ z ∈ M.neighbors a ∧ z ∈ M.neighbors b ∧ z ∈ M.neighbors c

private theorem common_old {z : Nat} (hx : ¬ M.vertex x)
    (ha : M.vertex a) (hb : M.vertex b) (hc : M.vertex c) (h : Common M a b c z) :
    Common (stack M f x) a b c z :=
  ⟨.inr h.1,(old_edge hx ha h.1).mpr h.2.1,(old_edge hx hb h.1).mpr h.2.2.1,
    (old_edge hx hc h.1).mpr h.2.2.2⟩

theorem companion (s : Stacked M) (hf : M.face f) : ∃ z, Common M f.a f.b f.c z := by
  induction s generalizing f with
  | tetra =>
    rcases f with ⟨i,j,k⟩
    simp [tetra] at hf
    refine ⟨6-i-j-k,?_⟩
    simp [Common,tetra,hf.2.2,show i<4 by omega,show j<4 by omega]
    omega
  | @insert M g x sm hg hx ih =>
    have aa : g.hit g.a := .inl rfl
    have bb : g.hit g.b := .inr (.inl rfl)
    have cc : g.hit g.c := .inr (.inr rfl)
    have third {a b c} (ha : g.hit a) (hb : g.hit b) (hc : g.hit c) (ac : a ≠ c) (bc : b ≠ c) :
        ∃ z, Common (stack M g x) a b x z := by
      have H := (regular sm).corner g hg
      refine ⟨c,.inr (H _ hc),
        (old_edge hx (H _ ha) (H _ hc)).mpr (corner_edge sm hg ha hc ac),
        (old_edge hx (H _ hb) (H _ hc)).mpr (corner_edge sm hg hb hc bc),?_⟩
      simpa [stack] using (show c = g.a ∨ c = g.b ∨ c = g.c from hc)
    obtain ⟨ab,bc,ac⟩ := (regular sm).distinct g hg
    rcases hf with ⟨hf,_⟩|rfl|rfl|rfl
    · obtain ⟨z,hz⟩ := ih hf
      have V := (regular sm).corner f hf
      exact ⟨_,common_old hx (V _ (.inl rfl)) (V _ (.inr (.inl rfl))) (V _ (.inr (.inr rfl))) hz⟩
    · exact third aa bb cc ac bc
    · exact third aa cc bb ab bc.symm
    · exact third bb cc aa ab.symm ac.symm

/-- Sorted vertex labels give the representative face in the initial
tetrahedron. During the induction only the set of corners matters. -/
theorem saturated (s : Stacked M) (ab : a < b) (bc : b < c)
    (ha : M.vertex a) (hb : M.vertex b) (hc : M.vertex c)
    (e : b ∈ M.neighbors a) (d : c ∈ M.neighbors b) (g : a ∈ M.neighbors c) :
    triple M a b c ∨ ∃ y z, y ≠ z ∧ Common M a b c y ∧ Common M a b c z := by
  induction s with
  | tetra =>
    exact .inl ⟨ab.ne,bc.ne,(ab.trans bc).ne,⟨a,b,c⟩,⟨ab,bc,hc⟩,.inl rfl,.inr (.inl rfl),.inr (.inr rfl)⟩
  | @insert M f x sm hf hx ih =>
    have fromX (u : Nat) (h : u ∈ (stack M f x).neighbors x) : f.hit u := by
      simpa [Face.hit,stack] using h
    have toX (u : Nat) (hu : M.vertex u) (h : x ∈ (stack M f x).neighbors u) : f.hit u := by
      by_contra no
      have ne : u ≠ x := fun e => hx (e ▸ hu)
      exact hx ((regular sm).neighbor _ _ hu (by simpa [stack,ne,no] using h))
    have H : ∀ v, (stack M f x).vertex v → v ≠ x → M.vertex v :=
      fun _ h ne => Or.resolve_left h ne
    by_cases A : a=x
    · subst x
      exact .inl (triple_rot.mp ((new_triple (regular sm) hx ab.ne.symm (ab.trans bc).ne.symm).mpr
        ⟨bc.ne,fromX _ e,toX _ (H _ hc (by omega)) g⟩) |> triple_rot.mp)
    by_cases B : b=x
    · subst x
      exact .inl (triple_rot.mp ((new_triple (regular sm) hx bc.ne.symm ab.ne).mpr
        ⟨(ab.trans bc).ne.symm,fromX _ d,toX _ (H _ ha A) e⟩))
    by_cases C : c=x
    · subst x
      exact .inl ((new_triple (regular sm) hx (ab.trans bc).ne bc.ne).mpr
        ⟨ab.ne,fromX _ g,toX _ (H _ hb B) d⟩)
    have va := H _ ha A
    have vb := H _ hb B
    have vc := H _ hc C
    rcases ih va vb vc ((old_edge hx va vb).mp e) ((old_edge hx vb vc).mp d)
      ((old_edge hx vc va).mp g) with ⟨p,q,r,k,hk,ka,kb,kc⟩|⟨y,z,ne,m,n⟩
    · by_cases eq : k=f
      · subst k
        obtain ⟨y,hy⟩ := companion sm hf
        have old (u) (hu : f.hit u) : y ∈ M.neighbors u := by
          rcases hu with rfl|rfl|rfl
          · exact hy.2.1
          · exact hy.2.2.1
          · exact hy.2.2.2
        exact .inr ⟨y,x,fun e => hx (e ▸ hy.1),
          common_old hx va vb vc ⟨hy.1,old _ ka,old _ kb,old _ kc⟩,
          .inl rfl,by simp [stack,A,ka],by simp [stack,B,kb],by simp [stack,C,kc]⟩
      · exact .inl ⟨p,q,r,k,.inl ⟨hk,eq⟩,ka,kb,kc⟩
    · exact .inr ⟨y,z,ne,common_old hx va vb vc m,common_old hx va vb vc n⟩

/-- A literal biclique gives a forbidden minor with singleton bags. -/
theorem no_biclique {n} (G : Graph n) (p : G.Planar) (L R : Fin 3 → Fin n)
    (l : Function.Injective L) (r : Function.Injective R)
    (e : ∀ i j, G.adj (L i) (R j) = true) : False := by
  let f := Sum.elim L R
  have ne (i j) : L i ≠ R j := by intro a; have := e i j; rw [a] at this; simp at this
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (l h)
    · exact (ne _ _ h).elim
    · exact (ne _ _ (Eq.symm h)).elim
    · exact congrArg Sum.inr (r h)
  apply Wagner.k33_minor_free G p
  refine ⟨⟨fun t => {f t},fun _ => Finset.singleton_nonempty _,?_,?_,?_⟩⟩
  · intro t
    rw [← connSet_iff_induce_connected]
    simpa using connSet_singleton (Wagner.toSimple G) (f t)
  · intro i j h
    simpa using inj.ne h
  · intro i j h
    refine ⟨f i,by simp,f j,by simp,?_⟩
    cases i <;> cases j
    · simp [K33,completeBipartiteGraph] at h
    · exact e _ _
    · exact SimpleGraph.Adj.symm (show (Wagner.toSimple G).Adj _ _ from e _ _)
    · simp [K33,completeBipartiteGraph] at h

end Recognition.RevisionClique
