import LeanPool.K5MinorFreeChoosability.Planar.Nonplanar
import SparseBoundary.GraphSubdivision
import SparseBoundary.GraphWeighted
import SparseBoundary.GraphPerm

/-! Adapted from HalfBound.ExactRotation. The bound on the number of
rotation steps needed at a vertex is increased from four to seven.

A small rotation certificate for connected graphs of maximum degree eight.
The packed-graph adapter and the dart enumeration are adapted from
`PackedMinor.lean` and `RotationVerifier.lean` in the recognition project.
Only the implication from a spherical rotation to planarity is needed.
To keep the check small enough for kernel reduction we certify the components
by a parent map and give lower bounds for the vertex and face cycle counts.
Euler's inequality forces equality. -/
namespace HalfBound.Strict.SeedRotation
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
    G.adj x (f x y) && g x (f x y) == y && reaches (f x) (p x) 7 y &&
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
      ((G.adj x (f x y) ∧ g x (f x y)=y) ∧ reaches (f x) (p x) 7 y) ∧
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
    have hx := meets 7 x (h _ _ x.adj).1.2
    rw [eq] at hx
    exact hx.trans (meets 7 y (h _ _ y.adj).1.2).symm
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

end HalfBound.Strict.SeedRotation


namespace HalfBound.Strict
open SparseBoundary

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem seed_of_rot (h : List ℕ) (t n k : ℕ) [NeZero n] [NeZero k]
    (g : Graph n) (c : SeedRotation.Code) (budget : t ≤ (h.length - 6) / 2)
    (degrees : (List.ofFn g.degree).Perm (h ++ List.replicate t 2))
    (plane : SeedRotation.check g k c) :
    ∃ t ≤ (h.length - 6) / 2, Planaric (h ++ List.replicate t 2) := by
  exact ⟨t, budget, (planaric_perm degrees).mp
    (Graph.planaric_profile (SeedRotation.sound plane))⟩


/- Cyclic neighbour lists in vertex order
[[1, 2, 6, 7, 4], [0, 4, 5, 8, 2], [0, 1, 5, 3, 6], [4, 7, 6, 2, 5], [0, 7, 3, 1], [3, 2, 8, 1], [0, 2, 3, 7], [0, 6, 3, 4], [1, 5]] -/
private theorem seed0 : ∃ t ≤ (([5, 5, 5, 5, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([5, 5, 5, 5, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [5, 5, 5, 5, 4, 4, 4, 4] 1 9 12 ⟨0x22b26bae7⟩
    ⟨0x10000000500000003000004000006000000000007030002010000000002080300000300000001000007000602040700050000000000030006000501020000080500000004000407000100060200,
     0x10000000500000000000306000004000300000002000007020000000001030800000000000007000301000407020500060000000003010005000006050000040000080002000602000700010400,
     0x10000010002000001,
     0x60000000700000003000a0b000004000b0000000902000307000000000508060000040000000a000500000a0b080500090000000009070008000102060000050000070001000302000400010000,
     0x30302020101010000000000,
     0x60706030208050407060201⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[1, 3, 7, 5, 4], [0, 4, 2, 6, 3], [1, 4, 5, 3, 6], [0, 1, 6, 2, 7], [0, 5, 8, 2, 1], [0, 7, 2, 8, 4], [2, 3, 1], [0, 3, 5], [4, 5]] -/
private theorem seed1 : ∃ t ≤ (([5, 5, 5, 5, 5, 5, 3, 3] : List ℕ).length - 6) / 2,
    Planaric ([5, 5, 5, 5, 5, 5, 3, 3] ++ List.replicate t 2) := by
  exact seed_of_rot [5, 5, 5, 5, 5, 5, 3, 3] 1 9 12 ⟨0x3052755fd⟩
    ⟨0x40500000000000000000005000003000000000001030200040200000000080007020000080000010005000002000000070601000001030506000400000003000200060004000500040107000300,
     0x40500000000000000030000000005000000000002010300020000000800070004050000000000080201000201000000060007000003040105000600000002000006040003000300070501000400,
     0x40001000000010001,
     0xb080000000000000009000200000300000000000a060700080300000b000900040b00000400000805000009070000000a010200000a080509000600000006000007050001000200030401000000,
     0x40202020101010000000000,
     0x80603050306020405070301⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[1, 4, 7, 6, 2, 5], [4, 0, 5, 8, 2], [3, 1, 5, 0, 6], [2, 6, 7, 4], [3, 7, 0, 1], [0, 2, 8, 1], [3, 2, 0, 7], [3, 6, 0, 4], [1, 5]] -/
private theorem seed2 : ∃ t ≤ (([6, 5, 5, 4, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([6, 5, 5, 4, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [6, 5, 5, 4, 4, 4, 4, 4] 1 9 12 ⟨0x22b269ee7⟩
    ⟨0x10000000500000000000306000004000300000002000007010000000000080002000000000007000301000407000200060000000003000001000506020000080000040005000602010700050400,
     0x10000000500000003000004000006000000000007030002020000000000000801000300000001000007000602000700040000000000010006000305050000000200080004000407020100060500,
     0x10000000002000001,
     0x7000000080000000a00020b00000300030000000a090004080000000000050700000b00000006000102000a09000b00060000000004080009000605070000000600080001000203050100040000,
     0x30302010101000000000000,
     0x40703020804050206070401⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[3, 4, 7, 6, 1, 5], [2, 3, 5, 8, 0, 6], [1, 6, 7, 4], [4, 0, 5, 1], [2, 7, 0, 3], [0, 8, 1, 3], [2, 1, 0, 7], [2, 6, 0, 4], [1, 5]] -/
private theorem seed3 : ∃ t ≤ (([6, 6, 4, 4, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([6, 6, 4, 4, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [6, 6, 4, 4, 4, 4, 4, 4] 1 9 12 ⟨0x22aa3af5d⟩
    ⟨0x10000000500000000000200060004000200000000010007010000000000000308000000000002070003000000010000000405000407000100000600000002080005030006000601030704000500,
     0x10000000500000002000000040006000000000000070201000000000001000803000200000000030007000000000100000504000601000700000400050000030002060008000407010305000600,
     0x10000000000010001,
     0x9000000050000000a0002000b00030003000000000a0604050000000008000900000b00000001070002000000000700000801000a06000b00000700090004080007060005000203050100000400,
     0x20201010101000000000000,
     0x40708050302050106070403⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[1, 7, 3, 8, 2, 4], [0, 6, 2, 5, 3, 7], [0, 3, 5, 1, 6, 4], [8, 0, 7, 1, 5, 2], [0, 2, 6], [1, 2, 3], [1, 4, 2], [0, 1, 3], [0, 3]] -/
private theorem seed4 : ∃ t ≤ (([6, 6, 6, 6, 3, 3, 3, 3] : List ℕ).length - 6) / 2,
    Planaric ([6, 6, 6, 6, 3, 3, 3, 3] ++ List.replicate t 2) := by
  exact seed_of_rot [6, 6, 6, 6, 3, 3, 3, 3] 1 9 12 ⟨0x916b397f⟩
    ⟨0x3000000000000000301000000000200010400000000000001030200000000000000060002000100020000080507000004010005000603000002030007050006020300000108040700,
     0x3000000000001000003000000000100040200000000000002010300000002000000000006020000010000050708000001030600000504000300020005060007030100000207080400,
     0x1010000000001,
     0x30000040000000000090001020000000000000b060000000000000a07080000000b0000000500000402000800000a09030000060a0b04000705000900070008060001030100000502040000,
     0x20201010101000000000000,
     0x40507030502040208030701⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[3, 4, 7, 6, 1, 5, 8], [2, 3, 5, 0, 6], [1, 6, 7, 4], [4, 0, 5, 1], [2, 7, 0, 3], [8, 0, 1, 3], [2, 1, 0, 7], [2, 6, 0, 4], [0, 5]] -/
private theorem seed5 : ∃ t ≤ (([7, 5, 4, 4, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([7, 5, 4, 4, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [7, 5, 4, 4, 4, 4, 4, 4] 1 9 12 ⟨0x21aa3af5d⟩
    ⟨0x5000000000200060004000200000000010007000000000008000301000000000002070003000000010000000405000407000100000600000002000005030006030601080704000500,
     0x5000002000000040006000000000000070201030000000001000008000200000000030007000000000100000504000601000700000400000000030002060005050407010308000600,
     0x10001,
     0x6000000000000000a0002000b00030003000000000a0704000000000009000506000b00000001080002000000000800000901000a07000b00000800000004090008070005060203050100000400,
     0x20201010100000000000000,
     0x40705030208050106070403⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[6, 1, 2, 3, 7], [6, 5, 4, 8, 0], [9, 8, 4, 3, 0], [7, 0, 2, 4, 5], [8, 1, 5, 3, 2], [6, 7, 3, 4, 1], [7, 5, 1, 0], [6, 0, 3, 5], [1, 4, 2, 9], [8, 2]] -/
private theorem seed6 : ∃ t ≤ (([5, 5, 5, 5, 5, 5, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([5, 5, 5, 5, 5, 5, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [5, 5, 5, 5, 5, 5, 4, 4, 4] 1 10 14 ⟨0x10416d31ebab⟩
    ⟨0x20000000000080000010000000002000904000000000006000500000300000500010000000007000003070001040006000001000003000208050000000000070500040002080400000003000000090000000504080000000600000601000007030200,
     0x20000000000080000020000000001000409000000000503000000000600000000070000000501000006010003070004000002000001000503080000000500040200000007000900000008040000030004000006050000000800000307000002010600,
     0x2010000010100000001,
     0x20000000000080000080000000007000902000000000d0b0004000000000000000d000000050100000d05000c0b0006000009000006000c0a070000000b000c0a000300040208000000090a0000030007000105060000000200000400000003020100,
     0x503030202020101010000000000,
     0x705070304080804050703020106⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[1, 3, 6, 4, 9], [0, 4, 5, 2, 8], [1, 5, 7, 3, 8], [0, 8, 2, 7, 6], [9, 0, 6, 5, 1], [2, 1, 4, 6, 7], [0, 3, 7, 5, 4], [2, 5, 6, 3], [2, 3, 1], [0, 4]] -/
private theorem seed7 : ∃ t ≤ (([5, 5, 5, 5, 5, 5, 5, 4, 3] : List ℕ).length - 6) / 2,
    Planaric ([5, 5, 5, 5, 5, 5, 5, 4, 3] ++ List.replicate t 2) := by
  exact seed_of_rot [5, 5, 5, 5, 5, 5, 5, 4, 3] 1 10 14 ⟨0x110ed9cd8ed⟩
    ⟨0x4000000000000010302000000000306000205000000000500040007000003000002070006000104000000000501000000090600020600000000070008000103000700080005000000000002050008000401000004000906000300,
     0x4000000000000020103000000000502000603000000000300070500000004000006040001000702000100000006000000050900000207000000080006000305000100070008000002000004000005000804000003000601000900,
     0x10200010000010001,
     0x4000000000000000000000a0701000000000d08000b09000000000b000d0c0200000300000d0c000500080600000000030c00000005040001090b0000000a0002000a08000600090007000007000005000006000104000002000301000000,
     0x504030202020101010000000000,
     0x705060803070802050904060301⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[1, 3, 8, 2, 7, 9], [5, 6, 3, 0, 7], [5, 7, 0, 8, 4], [0, 1, 6, 4, 8], [5, 2, 8, 3, 6], [1, 2, 4, 6], [5, 4, 3, 1], [9, 0, 2, 1], [0, 3, 4, 2], [0, 7]] -/
private theorem seed8 : ∃ t ≤ (([6, 5, 5, 5, 5, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([6, 5, 5, 5, 5, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [6, 5, 5, 5, 5, 4, 4, 4, 4] 1 10 14 ⟨0x811d0fd5b1b⟩
    ⟨0x7000000000002040000030000000000000001090200000000040301000500000000010006000402000003000502000608000000000004000800000601000400000705000000080000050306000000000701020900000008070300,
     0x7000000000003000400020100000000000000020900000000010504000300000000040002000106000002000306000805000000040001000600000008000005000408000000070000000507000600000307030200000001080900,
     0x1010200000001,
     0x50000000000000000000000000c020a00030000000000000004060500000000070d0b0008000000000d000900060700000a000b0d000c090000000c0008000b0000010200030600090a000000040000000706000800000105020400000001030000,
     0x403030202010101000000000000,
     0x508040405030605090702080301⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[4, 6, 8, 5, 1, 7], [2, 3, 7, 0, 5], [3, 1, 5, 6, 4], [2, 4, 9, 7, 1], [2, 6, 0, 9, 3], [2, 1, 0, 8, 6], [2, 5, 8, 0, 4], [0, 1, 3], [0, 6, 5], [3, 4]] -/
private theorem seed9 : ∃ t ≤ (([6, 5, 5, 5, 5, 5, 5, 3, 3] : List ℕ).length - 6) / 2,
    Planaric ([6, 5, 5, 5, 5, 5, 5, 3, 3] ++ List.replicate t 2) := by
  exact seed_of_rot [6, 5, 5, 5, 5, 5, 5, 3, 3] 1 10 14 ⟨0x186117a9f75⟩
    ⟨0x304000000000000050000000000060000000000000000030100000000080200050004000600020000000100080300000000000206000907000100000900040200000000040603010005000000000002000703000500050408010600000700,
     0x304000000000000000600000000050000000000000100000300050000020000040008000000080000000602010000000200000903000604000900000200010700000000050106040003000000030000000205000700060104080700000500,
     0x3000000000001010001,
     0xc00000000000000020d000000000300000000000008000500000d00000a01000b00020003000d0000000a06040000000b00000c0900010c0000000009000708000000000a060b090007000000080004000706000500020501030000000400,
     0x503020202010101000000000000,
     0x609040603070302070105080604⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[4, 6, 2, 5, 7, 1], [4, 0, 7, 9, 8, 3], [5, 0, 6, 3, 8], [4, 1, 8, 2, 6], [0, 1, 3, 6], [0, 2, 8, 7], [4, 3, 2, 0], [5, 9, 1, 0], [5, 2, 3, 1], [1, 7]] -/
private theorem seed10 : ∃ t ≤ (([6, 6, 5, 5, 4, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([6, 6, 5, 5, 4, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [6, 6, 5, 5, 4, 4, 4, 4, 4] 1 10 14 ⟨0x822e46e96f3⟩
    ⟨0x100000000000700000000000200010305000100000009000000000500000000000302000004000700000000000800020000000000000600030100020004000100060800000500030000080000060803090000000400000700000102070600050400,
     0x100000000000700000000000100020503000500000000000000090100000000000004030002000208000000000000070000000300000100000600010002000600080400000300000800060000050709000000030800000400000504020100060700,
     0x1010000000001000001,
     0x7000000000008000000000008000c0a0900080000000400000007050000000000010d0b0002000a08000000000300040000000d0000060000010009000b000d000c0600000c00020a000b0000030708050000060900000000000401030000020500,
     0x302020201010101000000000000,
     0x408030503080904010705020604⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[1, 7, 6, 2, 5, 9], [3, 4, 7, 0, 5, 2], [3, 1, 5, 0, 6, 8], [1, 2, 8, 4], [3, 8, 7, 1], [9, 0, 2, 1], [0, 7, 8, 2], [0, 1, 4, 6], [3, 2, 6, 4], [0, 5]] -/
private theorem seed11 : ∃ t ≤ (([6, 6, 6, 4, 4, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([6, 6, 6, 4, 4, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [6, 6, 6, 4, 4, 4, 4, 4, 4] 1 10 14 ⟨0x215ca629eb7⟩
    ⟨0x5000000040003020600000000000000060000040100020800000000000007000000000000000109020007010000000800030000040000000100080200000300080000010005060000000002070403000501000602090000050700,
     0x5000000020006040300000000000400010000000600070000000000080002010000000000000002090003080000000100070000020000000800010400000600000100080003050000040000030205000705000107020000060900,
     0x20000000101000001,
     0x500000000000000000b000d0c0a00000000000d000800000102000d02000000000b000300000000000000040905000c0d00000007000800000a0000000c00060700000b000309000a0006040000080000070609000105000102040000030000,
     0x403020201010101000000000000,
     0x704080302070403090502060701⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[4, 6, 2, 5, 7, 9, 1], [4, 0, 7, 8, 3], [5, 0, 6, 3, 8], [4, 1, 8, 2, 6], [0, 1, 3, 6], [0, 2, 8, 7], [4, 3, 2, 0], [5, 1, 9, 0], [5, 2, 3, 1], [0, 7]] -/
private theorem seed12 : ∃ t ≤ (([7, 5, 5, 5, 4, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([7, 5, 5, 5, 4, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [7, 5, 5, 5, 4, 4, 4, 4, 4] 1 10 14 ⟨0x812e46e96f3⟩
    ⟨0x7000000000200010305000000000001000000090500000000000302000004000700000000000800020000000000000600030100020004000100060800000500030000080000060003080000000400000701000902070600050400,
     0x7000000000100020503000100000000000000050900000000000004030002000208000000000000070000000300000100000600010002000600080400000300000800060000050007000000030800000407000504020100060900,
     0x10000000001000001,
     0x5000000000000060000000008000c0a0900060000000400000008050000000000010d0b0002000a08000000000300040000000d0000070000010009000b000d000c0700000c00020a000b0000030008060000070900000005000401030000020600,
     0x302020201010100000000000000,
     0x408030503080401090705020604⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[3, 1, 6, 9, 4, 7, 2], [3, 5, 8, 4, 6, 0], [3, 0, 7, 8, 5], [1, 0, 2, 5], [1, 7, 0, 6], [3, 2, 8, 1], [4, 9, 0, 1], [4, 8, 2, 0], [1, 5, 2, 7], [0, 6]] -/
private theorem seed13 : ∃ t ≤ (([7, 6, 5, 4, 4, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([7, 6, 5, 4, 4, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [7, 6, 5, 4, 4, 4, 4, 4, 4] 1 10 14 ⟨0x41a62a9b8fb⟩
    ⟨0x6000001000200000705000002000000080000000400000000000900000401000100000000020803000000000100000000070600000000010000050002000508000300000000070004000008060500000304000209000701030600,
     0x6000002000100000507000004000000000008000204000000000100000009000200000000010308000000010000000000060700000000020000000501000700000800050000030005000403080000000606000401000902070300,
     0x10000010000000001,
     0x300000000000400000c000800000d0900000900000005000c000604000000000a00000203000d00000000070b080000000904000000000a05000000000b0000000701000c06000d000b0000000008000a07090100000203000502000400060100,
     0x202020101010100000000000000,
     0x508030604080502070409060103⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[2, 7, 1, 5, 6, 4, 3], [2, 3, 8, 5, 0, 7, 9], [0, 3, 1, 7], [2, 0, 4, 1], [0, 6, 8, 3], [0, 1, 8, 6], [0, 5, 8, 4], [2, 9, 1, 0], [4, 6, 5, 1], [1, 7]] -/
private theorem seed14 : ∃ t ≤ (([7, 7, 4, 4, 4, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([7, 7, 4, 4, 4, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [7, 7, 4, 4, 4, 4, 4, 4, 4] 1 10 14 ⟨0x82720f88e7f⟩
    ⟨0x100000000000700000000050106000004000100000000000009000200040000080000000005000600000000000008010003000800000000000600000000000100000204000000000000010007030205090000000803000700000104060302070500,
     0x100000000000700000000040601000005000200000000000000090100050000000800000004000100080000000000060006000000000800000300000000000000010402000001000000000003070703000008000209000500000205010604030700,
     0x1010000000000000001,
     0xb000000000007000000000c0d0900000a0007000000000000010b02000d0000040c00000005000a000d000000000304000c000500000900000600000000000600080900000007000000000008010b0902000a000807000300000104030506000200,
     0x504010101010100000000000000,
     0x608090508030203040605010702⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[3, 5, 8, 2, 7, 1, 6], [4, 9, 3, 6, 0, 7, 2], [4, 1, 7, 0, 8, 5, 3], [4, 2, 0, 6, 1, 9], [3, 1, 2], [0, 2, 8], [0, 1, 3], [0, 2, 1], [0, 5, 2], [3, 1]] -/
private theorem seed15 : ∃ t ≤ (([7, 7, 7, 6, 3, 3, 3, 3, 3] : List ℕ).length - 6) / 2,
    Planaric ([7, 7, 7, 6, 3, 3, 3, 3, 3] ++ List.replicate t 2) := by
  exact seed_of_rot [7, 7, 7, 6, 3, 3, 3, 3, 3] 1 10 14 ⟨0xa250e597bf⟩
    ⟨0x1000300000000000200000000050000000000000001000200000000000000000301000000000000000800020000000000000103020004000001000200000906000500000301040007080300020000090604000700020103080005070600,
     0x1000300000000000000000500020000000000000000020100000000000001000003000200000000000000080000000000000201030001000000000900040602000001000803050004070400000300020907000600050201030006080700,
     0x1000000000100000001,
     0x8000900000000000200000d000300000000000000040b050000000000000a000600000d00000000000100020000000000000c070800090000000008000c0a0100030b000d0c010007040800050a0007090b000600020406010000030500,
     0x202010101010100000000000000,
     0x504020603090406010702080503⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[9, 3, 6, 5, 7, 4, 8, 1], [3, 0, 8, 2, 6], [4, 7, 5, 1, 8], [0, 9, 1, 6], [0, 7, 2, 8], [0, 6, 2, 7], [3, 1, 5, 0], [4, 0, 5, 2], [4, 2, 1, 0], [3, 0]] -/
private theorem seed16 : ∃ t ≤ (([8, 5, 5, 4, 4, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([8, 5, 5, 4, 4, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [8, 5, 5, 4, 4, 4, 4, 4, 4] 1 10 14 ⟨0x9176b5955d⟩
    ⟨0x3000000000002000100040000000002000004000500000000000001000503000000020000000700060000020000000008000701000000000000000609000405000107000008000002000300000006000803010405070806000900,
     0x3000000000000000402010000000000020005000400000000010000000305000002000000000600070002000000000007000800000001000000000906000104000708000005000000000200000608000301040503060709000800,
     0x10001,
     0x1000000000006000b090700000000040c000d0005000000000a000200080300000d030000000a0004000b05000000000c00060100000800000000000200090c000d0b00000a000007000a00000809000000060402030501000700,
     0x202020101010000000000000000,
     0x507040602030108040705060309⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[9, 1, 5, 4, 6, 2, 7, 8], [0, 9, 8, 5], [0, 6, 3, 7], [2, 6, 4, 5, 8, 7], [0, 5, 3, 6], [1, 3, 4, 0], [2, 0, 4, 3], [2, 3, 8, 0], [1, 0, 7, 3], [1, 0]] -/
private theorem seed17 : ∃ t ≤ (([8, 6, 4, 4, 4, 4, 4, 4, 4] : List ℕ).length - 6) / 2,
    Planaric ([8, 6, 4, 4, 4, 4, 4, 4, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [8, 6, 4, 4, 4, 4, 4, 4, 4] 1 10 14 ⟨0x38b1aeee63⟩
    ⟨0x1000003000000010000070000000000000803000200000000000302000004000000000000040003010000000003000600000500070204080500060000000000030000070000060805000000000000000901090802040600070500,
     0x1000000000000070003010003000000000200000800000000000004030002000000000003010000040000000300000500000600050802040600070000000003000000060000070009000008000000000508070204010500060900,
     0x2000001,
     0x10000070000000d000800000d000000000a0600070000000000040b09000500000000000c080002030000000b03000c00000400080d090c0b000a000000000a050000090000060100000008000000000200070604020300050100,
     0x303030202010000000000000000,
     0x705040703050807020604050109⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[1, 5, 6, 2, 3, 8, 4, 7], [0, 7, 4, 3, 2, 9, 5], [9, 1, 3, 0, 6], [1, 4, 8, 0, 2], [1, 7, 0, 8, 3], [1, 6, 0], [0, 5, 2], [1, 0, 4], [0, 3, 4], [1, 2]] -/
private theorem seed18 : ∃ t ≤ (([8, 7, 5, 5, 5, 3, 3, 3, 3] : List ℕ).length - 6) / 2,
    Planaric ([8, 7, 5, 5, 5, 3, 3, 3, 3] ++ List.replicate t 2) := by
  exact seed_of_rot [8, 7, 5, 5, 5, 3, 3, 3, 3] 1 10 14 ⟨0x6192728eff⟩
    ⟨0x10200000000000000040000030000000000010000000400000000020000000005000000000000000006010003000000000100070800000000000800010402010000090000000003060500040000030209000700040102060708030500,
     0x10200000000000003000000040000000000000000040100000000000000050002000000010000000000060000010000000800030700040000000100000208060000000000010009030200000009070403000500030405010802060700,
     0x1000000000000000001,
     0xb0c0000000000000d0500000600000000000700000800000000000200000c00030000000c0000000001020006080000000d000907000d0000000900040a050c00000300000a000b040b0000000c08090a000100050702010604030000,
     0x301010101010000000000000000,
     0x805090203040704080302060501⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[2, 9, 5, 8, 1, 7, 3, 6], [4, 3, 7, 0, 8, 5, 2], [4, 1, 9, 0, 6, 3], [4, 2, 6, 0, 7, 1], [2, 3, 1], [0, 1, 8], [0, 3, 2], [0, 1, 3], [0, 5, 1], [0, 2]] -/
private theorem seed19 : ∃ t ≤ (([8, 7, 6, 6, 3, 3, 3, 3, 3] : List ℕ).length - 6) / 2,
    Planaric ([8, 7, 6, 6, 3, 3, 3, 3, 3] ++ List.replicate t 2) := by
  exact seed_of_rot [8, 7, 6, 6, 3, 3, 3, 3, 3] 1 10 14 ⟨0x5231668fbf⟩
    ⟨0x2000000000100000000050000000000000000030100000000000002000003000000000000000008010000000000000103020000000100000200060407000000030001040009060005000002030704000805010302080006090700,
     0x2000000000000000005010000000000000100000300000000000000030002000100000000000000080000000000000201030000000002000100040706010000000003060004090000030008020405000702050103090007060800,
     0x100000001,
     0x1000200000000030000000b040000000000000a000506000000000000070d0000000b00000000000002030000000000000c0809000000060d0009000c0a0702000000000c0d00080100040a000b080902000501030507020006000400,
     0x202010101010000000000000000,
     0x304050703040603070108050902⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[3, 5, 8, 2, 7, 1, 9, 6], [4, 3, 6, 9, 0, 7, 2], [4, 1, 7, 0, 8, 5, 3], [4, 2, 0, 6, 1], [3, 1, 2], [0, 2, 8], [0, 1, 3], [0, 2, 1], [0, 5, 2], [0, 1]] -/
private theorem seed20 : ∃ t ≤ (([8, 7, 7, 5, 3, 3, 3, 3, 3] : List ℕ).length - 6) / 2,
    Planaric ([8, 7, 7, 5, 3, 3, 3, 3, 3] ++ List.replicate t 2) := by
  exact seed_of_rot [8, 7, 7, 5, 3, 3, 3, 3, 3] 1 10 14 ⟨0x3250e597bf⟩
    ⟨0x1000000000200000000050000000000000001000200000000000000000301000000000000000800020000000000000103020000000001000200000406000500000301040007080000020900030604000706020103080005070900,
     0x1000000000000000500020000000000000000020100000000000001000003000200000000000000080000000000000201030000000000000100040602000001000803050004070600000300020407000901050209030006080700,
     0x100000001,
     0x607000000000200000d000300000000000000040b050000000000000a000700000d00000000000100020000000000000c080900000000000009000c0a0100030b000d0c010008040700050a0008090b000606020407010000030500,
     0x202010101010000000000000000,
     0x504020603040609010702080503⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[3, 5, 8, 1, 9, 7, 2, 6], [4, 2, 7, 9, 0, 8, 5, 3], [4, 3, 6, 0, 7, 1], [4, 1, 0, 6, 2], [3, 2, 1], [0, 1, 8], [0, 2, 3], [0, 1, 2], [0, 5, 1], [0, 1]] -/
private theorem seed21 : ∃ t ≤ (([8, 8, 6, 5, 3, 3, 3, 3, 3] : List ℕ).length - 6) / 2,
    Planaric ([8, 8, 6, 5, 3, 3, 3, 3, 3] ++ List.replicate t 2) := by
  exact seed_of_rot [8, 8, 6, 5, 3, 3, 3, 3, 3] 1 10 14 ⟨0x3230e68fbf⟩
    ⟨0x1000000000100000000050000000000000000020100000000000000030002000000000000000008010000000000000201030000000002000100040006000001000003060004070005090003020407000807010203080005060900,
     0x1000000000000000005010000000000000001000200000000000002000003000100000000000000080000000000000103020000000000000200060401000000030001040007060700020008030504000901050902030006070800,
     0x100000001,
     0x40500000000020000000b03000000000000000a05060000000000000d070000000b0000000000000102000000000000080c090000000000000c000d08010000060d00090c000a0705030a000b080109000404020507010000060300,
     0x202010101010000000000000000,
     0x603050702040602070901080503⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[4, 11, 3, 2, 1], [0, 2, 6, 5, 9], [0, 3, 7, 6, 1], [0, 8, 7, 10, 2], [11, 0, 9, 5, 8], [9, 1, 6, 8, 4], [1, 2, 7, 8, 5], [2, 10, 3, 8, 6], [4, 5, 6, 7, 3], [1, 5, 4], [3, 7], [0, 4]] -/
private theorem seed22 : ∃ t ≤ (([5, 5, 5, 5, 5, 5, 5, 5, 5, 3] : List ℕ).length - 6) / 2,
    Planaric ([5, 5, 5, 5, 5, 5, 5, 5, 5, 3] ++ List.replicate t 2) := by
  exact seed_of_rot [5, 5, 5, 5, 5, 5, 5, 5, 5, 3] 2 12 16 ⟨0x891032f8993486f⟩
    ⟨0x40000000003000000070000000000000000000401000005000000000003070605040000000003000600020000080a00000000000508000100000702000000010400080009000006000000050b0000080000000009000200070a00000000000008000000000601000007000003000000000005090000060002030000000000000b02010400,
     0x400000000030000000700000000000000000001050000040000000000060504030700000000020003000800000a06000000000007020008000001050000000406000100080000090008000005000009000000000b0007000008000000000a000200000000030700000000060100000500000206000000000904000000000000010b030200,
     0x301030201010000000001,
     0x100000002000000000b00000008000000000000000000070c00000000000000000f0e0d020a0000000008000a000f00000b0900000000000f09000e000005060000000c0e0006000d000007000200000d00000c0000000001000b00020a00000000080003000000000809000003000504000007000005060000040000010000000000000002030400,
     0x6050404030302020101010000000000,
     0x80808050a0706070905060102030b04⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[1, 10, 8, 4, 9], [0, 9, 2, 5, 10], [1, 9, 3, 6, 5], [2, 9, 4, 7, 6], [0, 7, 11, 3, 9], [1, 2, 6, 8, 10], [2, 3, 7, 8, 5], [3, 11, 4, 8, 6], [0, 10, 5, 6, 7], [0, 4, 3, 2, 1], [0, 1, 5, 8], [4, 7]] -/
private theorem seed23 : ∃ t ≤ (([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4] : List ℕ).length - 6) / 2,
    Planaric ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4] ++ List.replicate t 2) := by
  exact seed_of_rot [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4] 1 12 18 ⟨0x482461fe1b161a65⟩
    ⟨0x40000070000000000000000000008000000050100000000000000030201000400050000000706000000000a04000006000300080b0000000000000508000200070300000001000a0008000000060200030000000b000000090000070000040006020007000900000000030000050100060009000000020000000a0000050009000801040000000900000a00,
     0x4000007000000000000000500000100000000080000000000000000040302010000000006050a0000000007030000040008000b06000000000000070300080002050000000800060002000000010a0007000300000000000b00000900000200040700090006000000000100000306000900050000050000000002000009000a0001040a0000000800000900,
     0x40000000302010002010001,
     0xe00000c0000000000000010000007000000010200000000000000040b08050000020000110f1000000000030c0000030011000e0d000000000000110d000f00090a00000010000f000a0000000607000e000b00030000000c000004000008000c0d000b000900000000050000090a0008000600000700000000060000050001000104020000000300000000,
     0x60505040303030202020101010000000000,
     0x80a080b0607040506030a05020904080a01⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[1, 9, 4, 7, 11, 6], [2, 9, 0, 6, 5], [3, 9, 1, 5, 10], [2, 10, 8, 4, 9], [3, 8, 7, 0, 9], [2, 1, 6, 8, 10], [1, 0, 7, 8, 5], [11, 0, 4, 8, 6], [3, 5, 6, 7, 4], [3, 4, 0, 1, 2], [3, 2, 5], [0, 7]] -/
private theorem seed24 : ∃ t ≤ (([6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] : List ℕ).length - 6) / 2,
    Planaric ([6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] ++ List.replicate t 2) := by
  exact seed_of_rot [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] 1 12 18 ⟨0x408581ff8a319a65⟩
    ⟨0x700000000000003000205000000000000000000000403020100000000040706030500000000000006000b0008000000040000000508000100000000070002000a00080000000106000000030700000000080000090008020400000009000a00000003010000000a0009000500000000000005020000090006060004000b01000700000900,
     0x700000000000002000503000000000000000000030201000400000000060503070400000006000004000800000000000b0000000700000800000005010008000600010000000a02000000000308000000090000070002040a000000080009000000050300000001000a00090000000200000006000005000907000100040b000900000600,
     0x200030000010002010001,
     0x4000000000000050000000000000b000c090000000000000000000e0a0701020000000011100c0f0d0000000500000f0011000300000004000000110500100000000800000c001000080000000b06000000020d0f0000000e00000300090e0c0000000d000a0000000b0a000000060009000700000007000000080000060001040001000305000200000000,
     0x60504030303020202010101000000000000,
     0x808070904080a0903050902060b07040901⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[1, 5, 9, 4, 11], [0, 11, 2, 6, 5], [1, 11, 3, 7, 6], [2, 11, 4, 8, 7], [0, 9, 8, 3, 11], [0, 1, 6, 10, 9], [1, 2, 7, 10, 5], [2, 3, 8, 10, 6], [3, 4, 9, 10, 7], [0, 5, 10, 8, 4], [5, 6, 7, 8, 9], [0, 4, 3, 2, 1]] -/
private theorem seed25 : ∃ t ≤ (([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ).length - 6) / 2,
    Planaric ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ List.replicate t 2) := by
  exact seed_of_rot [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 0 12 20 ⟨0xffc131989930e65⟩
    ⟨0x3020100040000050908070600000000000008000400000a000000000500070a0003000009040000000006000a0002000008030000000500000a0001000007020000090000000a00000000060100000803000000000b0000090400000702000008000b0000030000000601000007000b0002000000000500000006000b010004000000090b00000500,
     0x40302010000080706050900000000000005000a0000000800000004000904000a0000030700000000080003000a0000020600000007000002000a000001050000060a00000100000000000903000009000000000800000b020000040800000b0007000001000000030700000b0006000000000000020600000b0005040005000000010900000b00,
     0x500030201000002010001,
     0x40b08050000001312110f100000000000001000130000020e0000000300130e001200000c0d0000000012000d00110000090a0000001100000a000f0000060700000f100000070000000001020b00030e000000000c0000040800000c0d00000b0009000005000000090a000008000600000000000006070000050001040002000000010300000000,
     0x807060505040303030202020101010000000000,
     0xa0a0a090a080708040607030506020b04090501⟩
    (by decide) (by decide +kernel) (by decide +kernel)


/- Cyclic neighbour lists in vertex order
[[11, 1, 6, 5, 12, 13], [0, 11, 2, 7, 6], [1, 11, 3, 8, 7], [4, 9, 8, 2, 11], [12, 14, 9, 3, 11], [12, 0, 6, 10, 9], [0, 1, 7, 10, 5], [1, 2, 8, 10, 6], [2, 3, 9, 10, 7], [4, 5, 10, 8, 3], [5, 6, 7, 8, 9], [4, 3, 2, 1, 0], [14, 4, 13, 0, 5], [0, 12], [4, 12]] -/
private theorem seed26 : ∃ t ≤ (([6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ).length - 6) / 2,
    Planaric ([6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ List.replicate t 2) := by
  exact seed_of_rot [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 2 15 22 ⟨0x80840040c40ffc1388c8d18625⟩
    ⟨0x4000000000000000c0000000000000000000000000000000000000c0400000000000000000e0d000000050000000000000000000003020100040000000000050908070600000000000000000008000300000a050400000000000000070a0002000000090300000000000006000a0001000000080200000000000500000a0000000000070100000000090c00000a00000000000609000e0c000300000000000b0000000000000400080200000009000b0000000000030000070100000008000b0000000002000000060000000007000b000b0d0100000000050c0000000600,
     0x4000000000000000c0000000000000000000000000000000000000c050400000000000000000e0000000d0000000000000000000000040302010000000000080706050900000000000000000005000a0000040308000000000000000903000a0000000207000000000000080002000a0000000106000000000007000001000a000000000500000900060a00000000000000000c0c000b03000e000000000009000000000000020004090000000b0008000000000001000003080000000b0007000000000000000002070000000b0006000c050d0000000001060000000b00,
     0x40000000503020100000302010001,
     0xf000000000000001000000000000005000000000000000000000000100000000000000000040f0000000500000000000000000000000c090601000000000015141311120000000000000000001200150000100d0e00000000000000150e00140000000a0b00000000000014000b00130000000708000000000013000008001100000002030000100011120000030000000000040f00000c001000000000000d00000000000009000d0e0000000c000a00000000000600000a0b00000009000700000000010000000708000000060002000504000000000002030000000100,
     0x8070605050404030303020202010101000000000000,
     0xa0a0a090a090e0809040708030607020d0c0506010b⟩
    (by decide) (by decide +kernel) (by decide +kernel)

def seeds : List (List ℕ) :=
  [[5, 5, 5, 5, 4, 4, 4, 4],
   [5, 5, 5, 5, 5, 5, 3, 3],
   [6, 5, 5, 4, 4, 4, 4, 4],
   [6, 6, 4, 4, 4, 4, 4, 4],
   [6, 6, 6, 6, 3, 3, 3, 3],
   [7, 5, 4, 4, 4, 4, 4, 4],
   [5, 5, 5, 5, 5, 5, 4, 4, 4],
   [5, 5, 5, 5, 5, 5, 5, 4, 3],
   [6, 5, 5, 5, 5, 4, 4, 4, 4],
   [6, 5, 5, 5, 5, 5, 5, 3, 3],
   [6, 6, 5, 5, 4, 4, 4, 4, 4],
   [6, 6, 6, 4, 4, 4, 4, 4, 4],
   [7, 5, 5, 5, 4, 4, 4, 4, 4],
   [7, 6, 5, 4, 4, 4, 4, 4, 4],
   [7, 7, 4, 4, 4, 4, 4, 4, 4],
   [7, 7, 7, 6, 3, 3, 3, 3, 3],
   [8, 5, 5, 4, 4, 4, 4, 4, 4],
   [8, 6, 4, 4, 4, 4, 4, 4, 4],
   [8, 7, 5, 5, 5, 3, 3, 3, 3],
   [8, 7, 6, 6, 3, 3, 3, 3, 3],
   [8, 7, 7, 5, 3, 3, 3, 3, 3],
   [8, 8, 6, 5, 3, 3, 3, 3, 3],
   [5, 5, 5, 5, 5, 5, 5, 5, 5, 3],
   [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4],
   [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3],
   [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
   [6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]]


theorem seeds_ok : ∀ h ∈ seeds, ∃ t ≤ (h.length - 6) / 2,
    Planaric (h ++ List.replicate t 2) := by
  intro h hh
  simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed0
  · exact seed1
  · exact seed2
  · exact seed3
  · exact seed4
  · exact seed5
  · exact seed6
  · exact seed7
  · exact seed8
  · exact seed9
  · exact seed10
  · exact seed11
  · exact seed12
  · exact seed13
  · exact seed14
  · exact seed15
  · exact seed16
  · exact seed17
  · exact seed18
  · exact seed19
  · exact seed20
  · exact seed21
  · exact seed22
  · exact seed23
  · exact seed24
  · exact seed25
  · exact seed26

end HalfBound.Strict
