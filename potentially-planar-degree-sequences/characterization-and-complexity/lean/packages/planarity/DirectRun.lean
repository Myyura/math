import DirectRoute
import DirectSchedule
import DirectCache

/-! Coverage for the postorder-based catalogue. The witness code in the
first separator argument supplies the *actual* auxiliary graph used in
the second one. No search over subsets of the incidence order is needed. -/
namespace Recognition.DirectRun
open QuotientDP PlanarDegrees.Frontier PlanarDegrees.FrontierStep PlanarDegrees.Topology
open OverlayCoverage BoundaryState ShortBoundary Witness
open ElementaryCoverage (budget)
open ElementaryCompare (orderSize pattern)

private theorem blank_size (n : Nat) (r : Multiset Nat) (u k : Nat) :
    orderSize (blank n r u k) = 0 := by
  have h : StateIncidence.names (blank n r u k) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a
    rw [StateIncidence.names_mem]
    cases a <;> simp [StateIncidence.present,StateIncidence.hasVertex,StateIncidence.hasSide,blank]
  have len := congrArg List.length h
  have empty : List.finRange (StateIncidence.names (blank n r u k)).length = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_finRange,len]; rfl)
  simp only [orderSize,SparseCompare.blocks,empty,List.map_nil,List.filter_nil,List.dedup_nil,len]
  rfl

/-- For each true prefix, its own decoded word works. This is stronger
than existence of a narrow permutation of the abstract incidence graph. -/
theorem prefix_order {v f : Nat} (D : ClosedTrace v f) (terminal : f+1+4=2*(v+1))
    (read todo : List Face) (perm : (read++todo).Perm (List.ofFn D.faces))
    (ok : replay (read.flatMap Face.sides)=some s) (cov : Covered read s bs)
    {t d : State (v+1)} (M : Model read s t)
    (code : decode (v+1) bs t.remaining t.used t.faces=some d)
    (bw : (activeNames s).eraseDups.length ≤ 220*((v+1).sqrt+1))
    (sep : SeparatorInput.WeightedPlanarSeparator) :
    ∃ p, DirectSchedule.attempt d bs = some p := by
  classical
  rcases cov with ⟨rfl,_⟩ | ⟨k,C,tail,onto,parsed,len,keys,marks,links⟩
  · change some (blank _ _ _ _) = some d at code
    obtain rfl := Option.some.inj code
    exact ⟨_,DirectSchedule.attempt_empty _ (blank_size ..)⟩
  subst k
  have ne : bs ≠ [] := by
    rintro rfl
    change none = some C at parsed
    contradiction
  let L : OverlayRead.Labels read s C.ribbon.length C := ⟨tail,onto,keys,marks,links⟩
  obtain ⟨N⟩ := BoundaryState.names L (v+1) (fun _ h => ShortBoundary.bounds D read todo perm ok h)
  obtain ⟨r,view,iso⟩ := fill_named N ok t M
  have rd : some r = some d := by simpa [decode,ne,parsed,view] using code
  obtain rfl := Option.some.inj rd
  obtain ⟨E,lab,eq,hl⟩ := DirectSites.number L
  obtain ⟨R,pieces⟩ := DirectRoute.decoded M ok N iso lab eq hl
  have planar := TraceOverlay.prefix_planar D terminal read todo perm ok
  have cuts := ShadowRoutes.sorted_host E sep planar
  rw [←eq] at cuts
  let m := (DirectSites.ids C).length
  let b := (activeNames s).eraseDups.length
  let _ : Fintype (Nodes read s) := Fintype.ofFinset (Overlay.vertices read s).toFinset
    (fun _ => List.mem_toFinset)
  have num : m ≤ (Overlay.vertices read s).length := by
    have count : m = (Overlay.vertices read s).toFinset.card := by
      rw [← Fintype.card_fin m, Fintype.card_congr E]
      exact Fintype.card_ofFinset (p := {x | x∈Overlay.vertices read s})
        (Overlay.vertices read s).toFinset (fun _ => List.mem_toFinset)
    exact count ▸ List.toFinset_card_le _
  have sparse := SparseOverlay.retained_bound D terminal read todo perm s ok
  have span := (Overlay.size read s ok).2
  have small : m ≤ 10*b := by unfold b; omega
  have size : orderSize r ≤ 3*m := ShadowRoutes.model_order R
  have cap : m ≤ budget (v+1) := by unfold budget; unfold b at small; omega
  have fit : orderSize r ≤ budget (v+1) := by unfold budget; unfold b at small; omega
  have room : 3*(28*(m.sqrt+1)) ≤ ElementaryCoverage.width (v+1) := by
    have := Nat.sqrt_le_sqrt cap
    unfold ElementaryCoverage.width
    omega
  rw [DirectSchedule.attempt_decode r ne parsed]
  change ∃ p, DirectMatch.checked _ _ _ _ (DirectPieces.pieces _ _ _) = some p
  rw [←pieces]
  exact DirectMatch.checked_spec R cuts fit cap room

private theorem active_le (s : Inventory) :
    (activeNames s).eraseDups.length≤activeCost s := by
  have aux (xs : List Nat) : xs.length≤(xs.map (fun v => cost (s.redDegree v))).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.length_cons,List.map_cons,List.sum_cons];unfold cost at *;omega
  exact aux _

theorem ready (sep : SeparatorInput.WeightedPlanarSeparator) (x : Nat) (ds : List Nat) :
    DirectSearch.Ready x ds (DirectCache.schedule (x::ds).length) := by
  classical
  intro f C terminal degrees
  let keep := DirectSearch.keep (DirectCache.schedule (x::ds).length)
  obtain ⟨D,_,_,dc,col,color⟩ := OrderInput.repainted_trace C (Equiv.refl _)
  have weighted := SeparatorInput.host sep D terminal (fun v => cost (simpleDegree D.ledger.sealed v))
    (by intro i hi;simp [cost])
  obtain ⟨seq,perm,ordered⟩ := bounded_codes_permuted D terminal D.ledger.sealed
    (fun i _ h _ => ShortBoundary.seen D i h) (ShortBoundary.hostMass D terminal) weighted
  obtain ⟨fs,U,s,rows,run,done⟩ := OrderInput.literal_run D terminal col color seq.reverse ((List.reverse_perm _).trans perm)
  have target : (witnessDegrees D : Multiset Nat)=((x::ds : List Nat) : Multiset Nat) := Multiset.coe_eq_coe.mpr (dc ▸ degrees)
  rw [target] at run
  have len : fs.length=f+1 := by
    have a := congrArg List.length rows
    have b := perm.length_eq
    simp only [List.length_reverse,List.length_map,List.length_ofFn] at a b;omega
  suffices actual : Table.Path Same ((catalogue (x::ds)).filter keep) (successors (f+1))
      (start ((x::ds : List Nat) : Multiset Nat)) fs.length (prune s) from ⟨prune s,by rwa [len] at actual,done⟩
  apply cover_path _ run
  intro tail U t suffix subrun
  obtain ⟨past,eq⟩ := suffix
  have orderEq : seq=(tail.map FullDegrees.row).reverse++(past.map FullDegrees.row).reverse := by
    have h := congrArg List.reverse rows.symm
    simpa [←eq,List.map_append,List.reverse_append] using h
  let read := tail.map FullDegrees.row
  let todo := (past.map FullDegrees.row).reverse
  have permute : (read++todo).Perm (List.ofFn D.faces) := ((List.reverse_perm read).symm.append_right todo).trans (orderEq ▸ perm)
  obtain ⟨led,ok,bs,covered,short,sz⟩ := ordered _ _ orderEq read (List.reverse_perm _).symm
  obtain ⟨led',ok',M⟩ := CatalogueRun.model_of_run subrun
  rw [ok] at ok'
  obtain rfl := Option.some.inj ok'
  have bound (u) (h : live led u) : u<(x::ds).length := ShortBoundary.bounds D read todo permute ok h
  obtain ⟨d,code,same⟩ := state_round_trip covered ok bound (prune t) M
  have inCatalogue : d∈catalogue (x::ds) := by
    apply table_mem.mpr
    refine ⟨bs,t.remaining,t.used,t.faces,BoundaryState.length_cut _ _ _ short sz,
      (ResidualTable.mem_table ..).mpr ?_,?_,?_,code⟩
    · rw [←FullDegrees.histogram subrun];exact Multiset.le_add_right ..
    · rw [(FullDegrees.facts subrun).used];simpa using U.card_le_univ
    · have hist := (FullDegrees.facts subrun).faces
      have listEq := congrArg List.length eq
      simp only [List.length_append,List.length_cons] at *;omega
  let b := (activeNames led).eraseDups.length
  let n := ds.length+1
  have bw : b≤220*(n.sqrt+1) := by
    have le := active_le led
    have sh := Nat.lt_succ_sqrt n
    change _ ≤ 220^2*n at sz
    change b≤activeCost led at le
    nlinarith
  obtain ⟨p,planned⟩ := prefix_order D terminal read todo permute ok covered M code bw sep
  have saved : keep d = true := by
    apply DirectCache.hit d (BoundaryState.length_cut _ _ _ short sz) planned
    obtain ⟨_,h⟩ := same
    rw [←h.remaining,←h.used,←h.faces]
    exact code
  exact ⟨d,List.mem_filter.mpr ⟨inCatalogue,saved⟩,equivalence.symm same⟩

end Recognition.DirectRun
