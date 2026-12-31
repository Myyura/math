import RevisionMatching

/-! Lemma 3.3 for arbitrary sequences of marker tests. We start just
before the third full insertion so that its interchangeable new labels
can be assigned to the first requested matching. -/
namespace Recognition.RevisionTests
open Layers Forward Reduction RevisionMatching Stacking Rigidity
variable {A T U Z : Table} {q : Test} {qs : List Test}

/-- Positions below cut are eligible endpoints, those from cut up to
stop are eligible markers. The two sets can vary independently per test. -/
structure Legal (cut stop : Nat) (r : Test) : Prop where
  distinctM : (r.group.map Mark.marker).Nodup
  distinctZ : (r.group.map (endpoint r.side)).Nodup
  markers : ∀ a ∈ r.group, cut ≤ a.marker ∧ a.marker < stop
  original : ∀ a ∈ r.group, endpoint r.side a < cut
  small : 2*r.group.length ≤ cut

def Perfect (adj : Nat → Nat → Prop) (r : Test) : Prop :=
  ∃ f : Mark → Nat, (r.group.map f).Perm (r.group.map (endpoint r.side)) ∧
    ∀ a ∈ r.group, adj a.marker (f a)

private theorem legal_run {cut} (v : TableValid A.degrees) (lo : cut ≤ A.degrees.length)
    (h : ∀ t ∈ qs, Legal cut A.degrees.length t) :
    Run A (full::qs) ((full::qs).foldl layer A) := by
  have nd : (selectedLabels A full).Nodup := by simp [selectedLabels,full]
  have bd : ∀ i ∈ selectedLabels A full, i < A.degrees.length := by simp [selectedLabels,full]
  have go (ts : List Test) (T : Table) (vT : TableValid T.degrees)
      (ok : ∀ t ∈ ts, Legal cut A.degrees.length t)
      (grown : A.degrees.length ≤ T.fresh)
      (room : 2*T.fresh+cut ≤ 2*T.degrees.length) :
      Run T ts (ts.foldl layer T) := by
    induction ts generalizing T with
    | nil => exact .nil _
    | cons t ts ih =>
      have ht := ok t (by simp)
      have small := ht.small
      have bm {x} (hx : x ∈ t.group.map Mark.marker) : cut ≤ x ∧ x < T.fresh := by
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        obtain ⟨p,s⟩ := ht.markers a ha
        exact ⟨p,by omega⟩
      have be {x} (hx : x ∈ t.group.map (endpoint t.side)) : x < cut := by
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        exact ht.original a ha
      have bn {x} (hx : x ∈ List.range' T.fresh t.group.length) :
          T.fresh ≤ x ∧ x < T.degrees.length := by
        obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hx
        simp; omega
      have labels : (selectedLabels T t).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨List.nodup_append.mpr ⟨ht.distinctM,ht.distinctZ,?_⟩, List.nodup_range' 1,?_⟩
        · intro x hx y hy; have := bm hx; have := be hy; omega
        · intro x hx y hy
          have := bn hy
          rcases List.mem_append.mp hx with a|a
          · have := bm a; omega
          · have := be a; omega
      have bound : ∀ i ∈ selectedLabels T t, i < T.degrees.length := by
        intro i hi
        rcases List.mem_append.mp hi with a|a
        · rcases List.mem_append.mp a with b|b
          · have := bm b; omega
          · have := be b; omega
        · exact (bn a).2
      refine .cons vT labels bound (ih _ (valid_layer T t vT labels bound)
        (fun _ m => ok _ (List.mem_cons_of_mem _ m)) ?_ ?_)
      · change A.degrees.length ≤ T.degrees.length; omega
      · change 2*T.degrees.length+cut ≤ 2*(layer T t).degrees.length
        have := vT.1
        rw [layer_order]; omega
  refine .cons v nd bd (go qs _ (valid_layer A full v nd bd) h (Nat.le_refl _) ?_)
  change 2*A.degrees.length+cut ≤ 2*(layer A full).degrees.length
  have := v.1
  rw [layer_order]; simp only [full,List.length_nil]; omega

private theorem exact_hits {cut stop adj} (r : Test) (l : Legal cut stop r)
    (h : Hits adj r) : Perfect adj r := by
  obtain ⟨f,ok,inj⟩ := h
  refine ⟨f,?_,fun a ha => (ok a ha).2⟩
  have nf := (l.distinctM.of_map _).map_on inj
  have sub : r.group.map f ⊆ r.group.map (endpoint r.side) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (ok a ha).1
  apply List.perm_iff_count.mpr
  intro x
  have iff : x ∈ r.group.map f ↔ x ∈ r.group.map (endpoint r.side) := by
    refine ⟨fun h => sub h,fun hx => ?_⟩
    by_contra out
    have hn : (x :: r.group.map f).Nodup := .cons out nf
    have lt := hn.length_le_of_subset (l₂ := r.group.map (endpoint r.side))
      (fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ hx) (fun h => sub h))
    simp at lt
  rw [nf.count,l.distinctZ.count]
  simp only [iff]

private theorem recover {cut stop} {R : Model T.degrees} {S : Model Z.degrees}
    (trail : Trail T R qs Z S) (legal : ∀ t ∈ qs, Legal cut stop t)
    (size : cut ≤ stop ∧ stop ≤ T.fresh ∧ T.fresh ≤ T.degrees.length)
    (ind : ∀ i j, cut ≤ i → i < stop → cut ≤ j → j < stop → ¬ R.edge i j)
    (aux : ∀ i j, T.fresh ≤ i → T.fresh ≤ j → ¬ R.edge i j) :
    ∀ t ∈ qs, Perfect R.edge t := by
  induction trail with
  | nil => simp
  | @cons A t ts Z N S s _ ih =>
    intro r hr
    have ok := legal r hr
    rcases List.mem_cons.mp hr with rfl|h
    · have inj := (List.nodup_map_iff_inj_on (ok.distinctM.of_map _)).mp ok.distinctM
      exact exact_hits _ ok (hit_step s inj (fun a ha b hb =>
        ind _ _ (ok.markers a ha).1 (ok.markers a ha).2
          (ok.markers b hb).1 (ok.markers b hb).2) aux)
    · have next : ∀ i j, cut ≤ i → i < stop → cut ≤ j → j < stop → ¬ N.edge i j :=
        fun i j a b c d e => ind i j a b c d ((s.edges i j (by omega) (by omega)).mpr e)
      obtain ⟨f,pf,link⟩ := ih (fun _ m => legal _ (List.mem_cons_of_mem _ m))
        ⟨size.1,show stop ≤ A.degrees.length by omega,layer_ge _ _⟩ next s.independent r h
      refine ⟨f,pf,?_⟩
      intro a ha
      obtain ⟨b,hb,e⟩ := List.mem_map.mp (pf.mem_iff.mp (List.mem_map.mpr ⟨a,ha,rfl⟩))
      have := ok.original _ hb
      have := ok.markers _ ha
      exact (s.edges _ _ (by omega) (by omega)).mpr (link a ha)

/-- The same second-round model works for every test, including
overlapping or repeated requests in different rounds. -/
theorem reverse {cut} (v : TableValid A.degrees) (lo : cut ≤ A.degrees.length)
    (legal : ∀ t ∈ qs, Legal cut A.degrees.length t)
    (S : Model ((full::qs).foldl layer A).degrees)
    (markers : ∀ i j, cut ≤ i → i < A.degrees.length → cut ≤ j → j < A.degrees.length →
      ¬ S.edge i j) :
    ∃ R : Model A.degrees, (∀ t ∈ qs, Perfect R.edge t) ∧
      ∀ i j, i < A.degrees.length → j < A.degrees.length → (R.edge i j ↔ S.edge i j) := by
  obtain ⟨R,tr⟩ := reverse_run (legal_run v lo legal) S
  have eq := tr.induced
  refine ⟨R,?_,eq⟩
  cases tr with
  | @cons _ _ _ _ N _ s tail =>
    have bound (i j) (hi : i < A.degrees.length) (hj : j < A.degrees.length) :=
      (s.edges i j hi hj).symm.trans (eq i j hi hj)
    have h := recover tail legal ⟨lo,Nat.le_refl _,layer_ge _ _⟩
      (fun i j a b c d e => markers i j a b c d ((bound i j b d).mp e)) s.independent
    intro t ht
    obtain ⟨f,pf,link⟩ := h t ht
    refine ⟨f,pf,?_⟩
    intro a ha
    obtain ⟨b,hb,e⟩ := List.mem_map.mp (pf.mem_iff.mp (List.mem_map.mpr ⟨a,ha,rfl⟩))
    refine (s.edges _ _ ((legal _ ht).markers a ha).2 ?_).mpr (link a ha)
    rw [← e]
    exact ((legal _ ht).original _ hb).trans_le lo

/-- In the application the markers are the vertices of the second full
insertion. Peeling that layer supplies their independence automatically. -/
theorem peel (v : TableValid T.degrees)
    (legal : ∀ t ∈ qs, Legal T.degrees.length (layer T full).degrees.length t)
    (S : Model ((full::full::qs).foldl layer T).degrees) :
    ∃ R : Model (layer T full).degrees, (∀ t ∈ qs, Perfect R.edge t) ∧
      ∀ i j, i < (layer T full).degrees.length → j < (layer T full).degrees.length →
        (R.edge i j ↔ S.edge i j) := by
  have nd : (selectedLabels T full).Nodup := by simp [selectedLabels,full]
  have bd : ∀ i ∈ selectedLabels T full, i < T.degrees.length := by simp [selectedLabels,full]
  have valid := valid_layer T full v nd bd
  have run := legal_run valid (layer_ge T full) legal
  apply reverse valid (layer_ge T full) legal S
  obtain ⟨R,tr⟩ := reverse_run run S
  obtain ⟨s⟩ := reverse_step T full R v nd bd
  intro i j hi a hj b e
  exact s.independent _ _ hi hj ((tr.induced i j a b).mpr e)

private theorem prepare (R : Model T.degrees) (O : Omission (T := T) R q)
    (v : TableValid T.degrees) (labels : (selectedLabels T q).Nodup)
    (bounded : ∀ i ∈ selectedLabels T q, i < T.degrees.length)
    (r : Test) (nextND : (selectedLabels (layer T q) r).Nodup)
    (given : ∀ a ∈ r.group, R.edge a.marker (endpoint r.side a)) :
    ∃ N : Model (layer T q).degrees, (∀ i j, R.edge i j → N.edge i j) ∧
      Nonempty (Cover (T := layer T q) N r) ∧
      (StackedMap R.map → StackedMap N.map) := by
  classical
  let m (i : Fin r.group.length) := r.group[i.val]
  have req (i : Fin r.group.length) : R.edge (m i).marker (endpoint r.side (m i)) :=
    given (m i) (List.getElem_mem i.isLt)
  let x i := (req i).choose
  let y i := (req i).choose_spec.choose
  have nameX i : R.label (x i) = (m i).marker := (req i).choose_spec.choose_spec.1
  have nameY i : R.label (y i) = endpoint r.side (m i) := (req i).choose_spec.choose_spec.2.1
  have pair i : R.map.adj (x i) (y i) := (req i).choose_spec.choose_spec.2.2
  have sep (i j : Fin r.group.length) (ne : i ≠ j) :
      x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j := by
    have S := separate r nextND i j ne
    change (m i).marker ≠ (m j).marker ∧ (m i).marker ≠ endpoint r.side (m j) ∧
      endpoint r.side (m i) ≠ (m j).marker ∧ endpoint r.side (m i) ≠ endpoint r.side (m j) at S
    have := nameX i; have := nameX j; have := nameY i; have := nameY j
    grind
  obtain ⟨f,faces,inj⟩ := FaceTests.matching_faces R.map O.fill O.disjoint x y pair sep
  have nd := ofFn_unique f inj
  let N := extend R (O := O) (List.ofFn f) nd v labels bounded
  refine ⟨N,fun _ _ e => extend_edges R (List.ofFn f) nd v labels bounded e,⟨?_⟩,
    fun h => .subdivide h O.fill⟩
  exact {
    x := fun i => .inl (x i)
    y := fun i => .inl (y i)
    z := fun i => .inr (f i)
    labX := nameX
    labY := nameY
    labZ := extend_names R f nd v labels bounded
    face := faces
  }


private theorem next_round (R : Model T.degrees) (O : Omission (T := T) R q)
    (v : TableValid T.degrees) (labels : (selectedLabels T q).Nodup)
    (bounded : ∀ i ∈ selectedLabels T q, i < T.degrees.length)
    (r : Test) (nextND : (selectedLabels (layer T q) r).Nodup)
    (given : Perfect R.edge r) :
    ∃ N : Model (layer T q).degrees, (∀ i j, R.edge i j → N.edge i j) ∧
      Nonempty (Omission (T := layer T q) N r) ∧ (StackedMap R.map → StackedMap N.map) := by
  obtain ⟨f,pf,link⟩ := given
  let k := replacement (fun _ => f)
  let p : Test := ⟨false,r.group.map k⟩
  have eq : (selectedLabels (layer T q) p).Perm (selectedLabels (layer T q) r) := by
    simp only [selectedLabels,p,List.map_map,List.length_map]
    exact (List.Perm.append (List.Perm.refl _) pf).append (List.Perm.refl _)
  have nd := eq.nodup_iff.mpr nextND
  have h : ∀ a ∈ p.group, R.edge a.marker (endpoint p.side a) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact link a ha
  obtain ⟨N,keep,⟨C⟩,stacked⟩ := prepare R O v labels bounded p nd h
  let F := C.omission nd
  refine ⟨N,keep,⟨⟨F.fill,?_,F.disjoint⟩⟩,stacked⟩
  intro a
  exact eq.mem_iff.symm.trans (F.hits a)

private theorem grow (R : Model T.degrees) (O : Omission (T := T) R q)
    (run : Run T (q::qs) Z) (pass : ∀ t ∈ qs, Perfect R.edge t) :
    ∃ N : Model Z.degrees, (∀ i j, R.edge i j → N.edge i j) ∧
      (StackedMap R.map → StackedMap N.map) := by
  induction qs generalizing T q with
  | nil =>
    cases run with
    | cons v nd bd tail =>
      cases tail
      exact ⟨extend R (O := O) [] (by simp) v nd bd,
        fun _ _ e => extend_edges R [] (by simp) v nd bd e,fun h => .subdivide h O.fill⟩
  | cons r rs ih =>
    cases run with
    | cons v nd bd tail =>
      have nr : (selectedLabels (layer T q) r).Nodup := by cases tail; assumption
      obtain ⟨M,old,⟨f⟩,lift⟩ := next_round R O v nd bd r nr (pass r (by simp))
      have left : ∀ t ∈ rs, Perfect M.edge t := by
        intro t ht
        obtain ⟨g,p,a⟩ := pass _ (List.mem_cons_of_mem _ ht)
        exact ⟨g,p,fun _ h => old _ _ (a _ h)⟩
      obtain ⟨N,keep,stacked⟩ := ih M f tail left
      exact ⟨N,fun _ _ e => keep _ _ (old _ _ e),stacked ∘ lift⟩

/-- An arbitrary sequence of legal tests extends a common map. The
choice of a matching in one round is independent of all later choices. -/
theorem extend_tests {cut} (v : TableValid A.degrees) (lo : cut ≤ A.degrees.length)
    (legal : ∀ t ∈ qs, Legal cut A.degrees.length t)
    (R : Model A.degrees) (pass : ∀ t ∈ qs, Perfect R.edge t) :
    ∃ N : Model ((full::qs).foldl layer A).degrees, (∀ i j, R.edge i j → N.edge i j) ∧
      (StackedMap R.map → StackedMap N.map) :=
  grow R (allFaces R) (legal_run v lo legal) pass

end Recognition.RevisionTests
