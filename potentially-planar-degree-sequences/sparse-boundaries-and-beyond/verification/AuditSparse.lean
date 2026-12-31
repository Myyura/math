import HalfBound
import HalfBound.ExactFinalMiddle

/-! The type checks here use the manuscript's input domain and the
underlying simple graph predicate. They also check that no construction
lemma or collection of low-degree fillings is left as a parameter. -/
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Extremal HalfBound

example (d : List ℕ) (pos : ∀ x ∈ d, 1 ≤ x) (g : Graphic d)
    (vol : d.sum + 2*d.count 1 = 4*d.length) (no : ¬ Planaric d) :
    Budget.IsMinimum d 0 (if d.Perm [4,4,4,4,4] then 2 else 1) :=
  StreamLower.repair_minimum pos g vol no

example (d : List ℕ) (pos : ∀ x ∈ d, 1 ≤ x)
    (vol : d.sum + 2*d.count 1 ≤ 4*d.length) :
    StreamUpper.WordCost.Decides d (StreamUpper.accept (StreamUpper.unpack
      (StreamUpper.scan d.length d))) (57*d.length+496) ∧
    (StreamUpper.accept (StreamUpper.unpack (StreamUpper.scan d.length d)) = true ↔
      Planaric d) := StreamUpper.WordCost.linear_time d pos vol

example {Q : Type} {n b : ℕ} (hn : 12 ≤ n) (q : Q) (step : Q → ℕ → Q)
    (f : Q → Bool)
    (ok : ∀ d, d.length = n → d.Pairwise (· ≥ ·) → (∀ x ∈ d, 2 ≤ x) →
      Graphic d → d.sum ≤ 4*n → (f (d.foldl step q) = true ↔ Planaric d))
    (enc : StreamLower.FitsBits n (fun l => l.foldl step q) b) :
    n.log2 ≤ b+3 := by
  refine StreamLower.fold_logarithmic_bits hn q step f ?_ enc
  rintro d ⟨a,c,e,g,h⟩
  exact ok d a c e g h

example (p : ℕ) (hp : 8 ≤ p) :
    IsGreatest (budgets p) (M p) ∧ (p-4)/2 ≤ M p ∧ M p ≤ min (p-6) (p/2+15) :=
  extremal hp

example (d : List ℕ) (hp : 8 ≤ d.length) (core : ∀ x ∈ d, 3 ≤ x)
    (vol : d.sum + 12 = 6*d.length) (g : Graphic d) :
    (∀ t, (∃ G : Graph (d ++ List.replicate t 2).length,
      G.Realizes (d ++ List.replicate t 2) ∧ G.Planar) ↔ T d ≤ t) ∧
    (T d ≤ M d.length ∧ d.length - d.count 3 ≤ 105 + 12*(M d.length - T d)) :=
  ⟨append_iff hp core vol g, stable hp core vol g⟩

/- The large-order result is unconditional. The remaining examples check
the interfaces to the finite data. The actual certificate checks are run
separately by FiniteChecks/run.py. -/
example {p : ℕ} (hp : 235 ≤ p) :
    IsGreatest (budgets p) ((p-4)/2) ∧ M p = (p-4)/2 ∧ T (Spectrum.symmetric p) = M p :=
  exact_maximum_large hp

example {h : List ℕ} (hp : 235 ≤ h.length)
    (lo : ∀ d ∈ h, 3 ≤ d) (sum : h.sum + 12 = 6*h.length) (hg : Graphic h) :
    T h = M h.length ↔ h.Perm (Spectrum.symmetric h.length) ∨
      (h.length % 2 = 1 ∧ h.Perm (oddSecond h.length)) :=
  exact_equality_large hp lo sum hg

example {p : ℕ} {data : String} (hp : 8 ≤ p)
    (ok : StackCert.verifyStream p data = true) : M p = (p-4)/2 :=
  StackCert.exact_of_stream hp ok

example {keys extra : List StackCert.Key} {first second : String}
    (screen : Tests.scan (keys ++ extra) = true)
    (a : StackCert.verifyGroups keys first = true)
    (b : StackCert.verifyGroups extra second = true)
    {h : List ℕ} (hp : 32 ≤ h.length) (lo : ∀ d ∈ h, 3 ≤ d)
    (sum : h.sum + 12 = 6*h.length) (hg : Graphic h) :
    T h ≤ (h.length-4)/2 :=
  exact_middle (keys := keys ++ extra) screen
    (StackCert.GroupsCovered.append (StackCert.groups_of_verify a)
      (StackCert.groups_of_verify b)) hp lo sum hg

#print axioms SparseBoundary.first_boundary
#print axioms SparseBoundary.second_boundary
#print axioms SparseBoundary.upper_eight_core
#print axioms SparseBoundary.seven_core_obstruction
#print axioms SparseBoundary.second_boundary_invariant
#print axioms PlanarDegreeSequences.Support.Multi.support_minimum_formula
#print axioms PlanarDegreeSequences.Support.Multi.excess_leaves
#print axioms HalfBound.support_T
#print axioms SparseBoundary.StreamLower.repair_iff
#print axioms SparseBoundary.StreamLower.two_twos_suffice
#print axioms SparseBoundary.StreamLower.repair_minimum
#print axioms SparseBoundary.StreamUpper.graphic_iff_passes
#print axioms SparseBoundary.StreamUpper.correct
#print axioms SparseBoundary.StreamUpper.scan_prefix
#print axioms SparseBoundary.StreamUpper.streaming_upper
#print axioms SparseBoundary.StreamUpper.WordCost.all_gates
#print axioms SparseBoundary.StreamUpper.WordCost.linear_time
#print axioms SparseBoundary.StreamLower.sample_promise
#print axioms SparseBoundary.StreamLower.sample_iff
#print axioms SparseBoundary.StreamLower.separate
#print axioms SparseBoundary.StreamLower.reachable_states
#print axioms SparseBoundary.StreamLower.logarithmic_bits
#print axioms SparseBoundary.StreamLower.fold_logarithmic_bits
#print axioms HalfBound.dense_margin
#print axioms HalfBound.graphic_iff_cap
#print axioms PlanarDegreeSequences.Spectrum.fixed_order_spectrum
#print axioms PlanarDegreeSequences.Extremal.symmetric_witness
#print axioms HalfBound.stack_planar
#print axioms HalfBound.patch
#print axioms HalfBound.Trace.sound
#print axioms HalfBound.Delivers.planar
#print axioms HalfBound.small
#print axioms HalfBound.allocate
#print axioms HalfBound.Trace.faces
#print axioms HalfBound.allocation_faces
#print axioms HalfBound.spend_bounds
#print axioms HalfBound.icosa
#print axioms HalfBound.low
#print axioms HalfBound.wedge
#print axioms HalfBound.bridge
#print axioms HalfBound.cone
#print axioms HalfBound.fiveSeed
#print axioms HalfBound.even_seed
#print axioms HalfBound.better_low
#print axioms HalfBound.better_low_iff
#print axioms HalfBound.spoke_cone
#print axioms HalfBound.better_apex
#print axioms HalfBound.cost_of_spend
#print axioms HalfBound.split_list
#print axioms HalfBound.raise_apex
#print axioms HalfBound.assemble
#print axioms HalfBound.build
#print axioms HalfBound.minimum
#print axioms HalfBound.append_iff
#print axioms HalfBound.constructive_upper
#print axioms HalfBound.extremal
#print axioms HalfBound.half_order
#print axioms HalfBound.stable
#print axioms HalfBound.bounded_gap
#print axioms HalfBound.almost_all_three

/- Sharp bounds and the large-order equality classes. -/
#print axioms HalfBound.exact_allocate_general
#print axioms HalfBound.exact_small_allocate_general
#print axioms HalfBound.exact_many_three
#print axioms HalfBound.exact_peak_strong
#print axioms HalfBound.strip_pack
#print axioms HalfBound.exactPatch
#print axioms HalfBound.FlexPack.realize
#print axioms HalfBound.SevenPack.realize
#print axioms HalfBound.T_perm
#print axioms HalfBound.T_symmetric
#print axioms HalfBound.oddSecond_distinct
#print axioms HalfBound.oddSecond_core
#print axioms HalfBound.oddSecond_witness
#print axioms HalfBound.T_oddSecond
#print axioms HalfBound.exact_narrow
#print axioms HalfBound.exact_rigidity
#print axioms HalfBound.exact_graph_large
#print axioms HalfBound.exact_maximum_large
#print axioms HalfBound.exact_equality_large

/- Soundness of the finite checks, independent of the data. -/
#print axioms HalfBound.StackCert.replay
#print axioms HalfBound.StackCert.sound
#print axioms HalfBound.StackCert.mem_enumerate
#print axioms HalfBound.StackCert.mem_degrees
#print axioms HalfBound.StackCert.exact_of_degrees
#print axioms HalfBound.StackCert.exact_of_stream
#print axioms HalfBound.StackCert.walkHigh_sound
#print axioms HalfBound.StackCert.groups_of_verify
#print axioms HalfBound.StackCert.GroupsCovered.append

/- From the arithmetic tests to planar realizations. -/
#print axioms HalfBound.pay_ico
#print axioms HalfBound.pay_one
#print axioms HalfBound.pay_two
#print axioms HalfBound.pay_three
#print axioms HalfBound.pay_four
#print axioms HalfBound.prepare_slots
#print axioms HalfBound.screen_pay
#print axioms HalfBound.Coin.graph
#print axioms HalfBound.Pack.paid
#print axioms HalfBound.pair_paid
#print axioms HalfBound.glue_law
#print axioms HalfBound.Rotation.sound
#print axioms HalfBound.later_low
#print axioms HalfBound.low_completion
#print axioms HalfBound.finish_mixed
#print axioms HalfBound.exact_middle_one
#print axioms HalfBound.exact_middle_pair
#print axioms HalfBound.exact_middle_allocate
#print axioms HalfBound.exact_middle
