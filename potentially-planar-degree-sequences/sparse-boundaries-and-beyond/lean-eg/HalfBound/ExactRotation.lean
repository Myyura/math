import LeanPool.K5MinorFreeChoosability.Planar.Nonplanar
import SparseBoundary.GraphSubdivision

/-! A small rotation certificate for connected graphs of maximum degree five.
The packed-graph adapter and the dart enumeration are adapted from
`PackedMinor.lean` and `RotationVerifier.lean` in the recognition project.
Only the implication from a spherical rotation to planarity is needed.
To keep the check small enough for kernel reduction we certify the components
by a parent map and give lower bounds for the vertex and face cycle counts.
Euler's inequality forces equality. -/
namespace HalfBound.Rotation
open SparseBoundary LeanPool.K5MinorFreeChoosability Equiv Equiv.Perm

def toSimple {n : Nat} (G : Graph n) : SimpleGraph (Fin n) where
  Adj i j := G.adj i j = true
  symm := ⟨fun i j h => (G.adj_comm i j) ▸ h⟩
  loopless := ⟨fun x h => by simp at h⟩

@[simp] theorem toSimple_adj {n : Nat} (G : Graph n) (x y : Fin n) :
    (toSimple G).Adj x y ↔ G.adj x y = true := Iff.rfl

private def side (i : Fin 6) : Fin 3 ⊕ Fin 3 :=
  if h : i.val < 3 then Sum.inl ⟨i.val,h⟩ else Sum.inr ⟨i.val-3,by omega⟩

private theorem side_inj : Function.Injective side := by
  intro i j h
  apply Fin.ext
  unfold side at h
  split at h <;> split at h <;> simp [Fin.ext_iff] at h <;> omega

private theorem side_adjacency (i j : Fin 6) : Graph.biclique33 i j = true ↔ K33.Adj (side i) (side j) := by
  simp only [side,Graph.biclique33]
  split <;> split <;> simp_all [K33,completeBipartiteGraph]

/-- Reverse conversion takes the underlying finite set of each packed bag. -/
private theorem conn_of_list {n : Nat} (G : Graph n) (xs : List (Fin n)) (h : G.connected xs) :
    ConnSet (toSimple G) (xs.toFinset : Set (Fin n)) := by
  match xs with
  | [] => contradiction
  | [a] => simpa using connSet_singleton (toSimple G) a
  | a::b::xs =>
    obtain ⟨link,rest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x,hx,e⟩ := List.any_eq_true.mp link
    have ih := conn_of_list G (b::xs) rest
    have add := ih.insert_adj (b := x) (by simpa using hx) (a := a) (show (toSimple G).Adj a x from e)
    simpa using add

private theorem abstract_model {n k : Nat} {W : Type} (G : Graph n) (H : SimpleGraph W)
    (R : Fin k → Fin k → Bool) (label : W → Fin k) (inj : Function.Injective label)
    (required : ∀ i j, H.Adj i j → R (label i) (label j) = true)
    (bags : Fin k → List (Fin n)) (given : G.minorTest R bags) :
    Nonempty (MinorModel (toSimple G) H) := by
  classical
  obtain ⟨conn,dis,link⟩ := Graph.bag_data given
  let br (u) := (bags (label u)).toFinset
  have hc u : ConnSet (toSimple G) (br u : Set (Fin n)) := conn_of_list G _ (conn _)
  refine ⟨{
    branch := br
    branch_nonempty := fun i => (hc i).1
    branch_connected := fun i => (connSet_iff_induce_connected _ _).mp (hc i)
    branch_disjoint := ?_
    branch_adjacent := ?_ }⟩
  · intro a b ne
    apply Finset.disjoint_left.mpr
    intro x hx₁ hx₂
    exact dis _ _ (inj.ne ne) x (List.mem_toFinset.mp hx₁) (List.mem_toFinset.mp hx₂)
  · intro a b h
    obtain ⟨u,hu,v,hv,e⟩ := link _ _ (required a b h)
    exact ⟨u,List.mem_toFinset.mpr hu,v,List.mem_toFinset.mpr hv,e⟩

private def sideLabel : Fin 3 ⊕ Fin 3 → Fin 6
  | Sum.inl i => ⟨i.val, by omega⟩
  | Sum.inr i => ⟨i.val+3, by omega⟩

private theorem label_side : ∀ x, side (sideLabel x) = x := by decide

private theorem packed {n : Nat} (G : Graph n) (h : IsPlanar (toSimple G)) : G.Planar := by
    obtain ⟨c₅,c₃₃⟩ := noK5_noK33_of_isPlanar h
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨M⟩ := abstract_model G (⊤ : SimpleGraph (Fin 5)) Graph.clique5 id
        Function.injective_id (fun i j h => by simpa [Graph.clique5] using h) b hb
      exact c₅ ⟨M⟩
    · rintro ⟨b,hb⟩
      have inj : Function.Injective sideLabel := fun a b e => by simpa [label_side] using congrArg side e
      exact c₃₃ (abstract_model G K33 Graph.biclique33 sideLabel inj (fun i j edge =>
        (side_adjacency _ _).mpr (by simpa [label_side] using edge)) b hb)

private def pairs (G : Graph n) := ((List.finRange n).product (List.finRange n)).filter
  (fun p => G.adj p.1 p.2)

private def dartOf (G : Graph n) (p : {p // p ∈ pairs G}) : (toSimple G).Dart :=
  ⟨p.val,(List.mem_filter.mp p.property).2⟩

def darts (G : Graph n) := (pairs G).attach.map (dartOf G)

private theorem all_darts (G : Graph n) (d : (toSimple G).Dart) : d ∈ darts G := by
  have h : d.toProd ∈ pairs G := List.mem_filter.mpr ⟨List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,d.adj⟩
  exact List.mem_map.mpr ⟨⟨_,h⟩,List.mem_attach ..,rfl⟩

private theorem unique_darts (G : Graph n) : (darts G).Nodup := by
  have h : (pairs G).Nodup := List.filter_sublist.nodup ((List.nodup_finRange n).product (List.nodup_finRange n))
  apply h.attach.map
  intro x y equ
  exact Subtype.ext (congrArg SimpleGraph.Dart.toProd equ)

private theorem dart_card (G : Graph n) : (darts G).length = Nat.card (toSimple G).Dart := by
  classical
  have h : (darts G).toFinset = Finset.univ := Finset.eq_univ_of_forall (fun d => List.mem_toFinset.mpr (all_darts G d))
  rw [← List.toFinset_card_of_nodup (unique_darts G),h,Finset.card_univ,Nat.card_eq_fintype_card]


private theorem cycle_lower {D : Type} [Finite D] {k : ℕ}
    (σ : Perm D) (name : D → Fin k) (onto : Function.Surjective name)
    (step : ∀ x, name x = name (σ x)) : k ≤ cycleCount σ := by
  let f : Quotient (SameCycle.setoid σ) → Fin k :=
    Quotient.lift name fun _ _ h => sameCycle_of_step (Setoid.ker name) step h
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨x,rfl⟩ := onto a
    exact ⟨Quotient.mk _ x,rfl⟩
  simpa [cycleCount,numClasses] using Nat.card_le_card_of_surjective f sur

/-- Each field packs one byte per entry in row-major order. Unused cells
carry no information. Forward and backward maps change only the head of
an outgoing dart. Every such dart must reach its designated parent dart. -/
structure Code where
  forward : ℕ
  backward : ℕ
  parent : ℕ
  label : ℕ
  start : ℕ
  finish : ℕ

private def atByte (n : ℕ) [NeZero n] (data i : ℕ) : Fin n :=
  Fin.ofNat n ((data >>> (8*i)) % 256)

private def entry {n : ℕ} (k : ℕ) [NeZero k] (data : ℕ) (x y : Fin n) :=
  atByte k data (x.val*n+y.val)

private def reaches {n : ℕ} (f : Fin n → Fin n) (p : Fin n) : ℕ → Fin n → Bool
  | 0, x => x == p
  | r+1, x => x == p || reaches f p r (f x)

def check {n : ℕ} (G : Graph n) (k : ℕ) [NeZero n] [NeZero k] (c : Code) : Bool :=
  let f := entry (n:=n) n c.forward
  let g := entry (n:=n) n c.backward
  let p := fun i : Fin n => atByte n c.parent i.val
  let a := entry (n:=n) k c.label
  (List.finRange n).all (fun x => G.adj x (p x) && (x == 0 || decide (p x < x))) &&
  (pairs G).all (fun e =>
    let x := e.1
    let y := e.2
    G.adj x (f x y) && g x (f x y) == y && reaches (f x) (p x) 4 y &&
    a x y == a y (f y x)) &&
  (List.finRange k).all (fun i =>
    let x := atByte n c.start i.val
    let y := atByte n c.finish i.val
    G.adj x y && a x y == i) &&
  decide ((pairs G).length+4 ≤ 2*(n+k))

private theorem connected {n} [NeZero n] {G : Graph n} (σ : Perm (toSimple G).Dart)
    (rot : IsRotationSystem (toSimple G) σ) (parent : Fin n → (toSimple G).Dart)
    (fst : ∀ x, (parent x).fst = x) (less : ∀ x, x=0 ∨ (parent x).snd < x) :
    numComponents σ (dartSymm (toSimple G)) ≤ 1 := by
  classical
  let s := compSetoid σ (dartSymm (toSimple G))
  have root (x : Fin n) : s (parent x) (parent 0) := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      rcases less x with hx|hx
      · subst x; exact s.refl _
      refine s.trans (compSetoid_right _ _ _) (s.trans ?_ (ih _ hx))
      exact compSetoid_of_sameCycle_left (rot.sameCycle _ _ (fst _).symm)
  have all (d : (toSimple G).Dart) : s d (parent 0) :=
    s.trans (compSetoid_of_sameCycle_left (rot.sameCycle _ _ (fst d.fst).symm)) (root _)
  change Nat.card (Quotient s) ≤ 1
  apply Finite.card_le_one_iff_subsingleton.mpr
  exact ⟨fun x y => Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (s.trans (all a) (s.symm (all b)))⟩

theorem sound {n k} [NeZero n] [NeZero k] {G : Graph n} {c : Code}
    (ok : check G k c) : G.Planar := by
  classical
  let f := entry (n:=n) n c.forward
  let g := entry (n:=n) n c.backward
  let p := fun i : Fin n => atByte n c.parent i.val
  let a := entry (n:=n) k c.label
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hs,hv⟩,hf⟩,bound⟩ := ok
  have h (x y : Fin n) (e : G.adj x y) :
      ((G.adj x (f x y) ∧ g x (f x y)=y) ∧ reaches (f x) (p x) 4 y) ∧
        a x y = a y (f y x) :=
    hv (x,y) (by simp [pairs,e])
  let parent (x : Fin n) : (toSimple G).Dart := ⟨(x,p x),(hs x).1⟩
  let next (d : (toSimple G).Dart) : (toSimple G).Dart :=
    ⟨(d.fst,f d.fst d.snd),(h _ _ d.adj).1.1.1⟩
  have inj : Function.Injective next := by
    intro x y eq
    have e := congrArg (fun d : (toSimple G).Dart => (d.fst,g d.fst d.snd)) eq
    change (_,g x.fst (f x.fst x.snd)) = (_,g y.fst (f y.fst y.snd)) at e
    rw [(h _ _ x.adj).1.1.2,(h _ _ y.adj).1.1.2] at e
    exact SimpleGraph.Dart.ext _ _ e
  let σ := Equiv.ofBijective next (inj.bijective_of_finite)
  have meets (r : ℕ) (d : (toSimple G).Dart)
      (reach : reaches (f d.fst) (p d.fst) r d.snd) : SameCycle σ d (parent d.fst) := by
    induction r generalizing d with
    | zero =>
      have eq : d.snd = p d.fst := beq_iff_eq.mp reach
      have e : d = parent d.fst := SimpleGraph.Dart.ext _ _ (Prod.ext rfl eq)
      rw [← e]
    | succ r ih =>
      rcases Bool.or_eq_true_iff.mp reach with here|there
      · have eq : d.snd = p d.fst := beq_iff_eq.mp here
        have e : d = parent d.fst := SimpleGraph.Dart.ext _ _ (Prod.ext rfl eq)
        rw [← e]
      exact sameCycle_apply_left.mp (ih (σ d) there)
  have rot : IsRotationSystem (toSimple G) σ := by
    refine ⟨fun _ => rfl, fun x y eq => ?_⟩
    have hx := meets 4 x (h _ _ x.adj).1.2
    rw [eq] at hx
    exact hx.trans (meets 4 y (h _ _ y.adj).1.2).symm
  have cc := connected (G:=G) σ rot parent (fun _ => rfl) (fun x => (hs x).2)
  have vc := cycle_lower σ (fun d => d.fst) (fun x => ⟨parent x,rfl⟩) (fun _ => rfl)
  have fc : k ≤ cycleCount (σ * dartSymm (toSimple G)) := by
    refine cycle_lower _ (fun d => a d.fst d.snd) ?_ (fun d => (h _ _ d.adj).2)
    exact fun i => ⟨⟨(_,_),(hf i).1⟩,(hf i).2⟩
  have ec := card_dart_eq_two_mul (toSimple G)
  have dc := dart_card G
  simp only [darts,List.length_map,List.length_attach] at dc
  apply packed G
  refine ⟨⟨σ,rot,?_⟩⟩
  have nn := eulerDefect_nonneg σ (dartSymm (toSimple G))
  unfold eulerDefect at *
  omega

end HalfBound.Rotation
