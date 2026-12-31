import RevisionBase
import StackedGraph
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic.Ring

/-! The promise in §3.4, including NO instances. Start from the path cube,
then use the cyclic allocation lemma in three batches for roots, items
and starts. Each remaining operation spends a unit of item demand and
a unit of root demand. It joins a new vertex to these two vertices and
one degree-three vertex. The old degree-three vertex becomes a four
and the new degree-three vertex takes its place. -/
namespace Recognition.RevisionConnectivity
open Reduction RevisionBase Promise Connectivity SparseBoundary SourceMap

private theorem indices {xs ys : List Nat} (p : xs.Perm ys) :
    ∃ f : Fin ys.length → Fin xs.length, Function.Injective f ∧
      ∀ i, xs[(f i).val] = ys[i.val] := by
  induction p with
  | nil => exact ⟨id,Function.injective_id,fun _ => rfl⟩
  | cons x _ ih =>
    obtain ⟨f,hi,he⟩ := ih
    let g : Fin (_+1) → Fin (_+1) := Fin.cases 0 (fun i => (f i).succ)
    refine ⟨g,?_, Fin.cases rfl (fun i => he i)⟩
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp [g,hi.eq_iff]
    intro e; have := congrArg Fin.val e; simp at this
  | swap x y l =>
    let f : Fin (l.length+2) → Fin (l.length+2) :=
      Fin.cases (Fin.succ 0) (Fin.cases 0 (fun j => j.succ.succ))
    have inv (i) : f (f i) = i := by
      refine Fin.cases rfl (fun j => ?_) i
      exact Fin.cases rfl (fun _ => rfl) j
    exact ⟨f,Function.LeftInverse.injective (g := f) inv,
      Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j)⟩
  | trans _ _ i1 i2 =>
    obtain ⟨f,hf,ef⟩ := i1
    obtain ⟨g,hg,eg⟩ := i2
    exact ⟨f ∘ g,hf.comp hg,fun i => (ef _).trans (eg i)⟩

/-- Simultaneously transport the realization and deletion connectivity. -/
theorem permute {xs ys : List Nat} (p : xs.Perm ys)
    (h : ThreeConnectedRow xs) : ThreeConnectedRow ys := by
  obtain ⟨hn,G,real,rob⟩ := h
  obtain ⟨f,inj,degree⟩ := indices p
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [p.length_eq]⟩
  let e := Equiv.ofBijective f bij
  refine ⟨hn.trans p.length_eq.le,G.restrict f,?_,?_⟩
  · have onto : ((List.finRange ys.length).map f).Perm (List.finRange xs.length) := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map inj)
        (List.nodup_finRange _)).mpr
      intro i
      obtain ⟨j,rfl⟩ := bij.surjective i
      simp
    intro i
    have len := (onto.filter (G.adj (f i))).length_eq
    rw [List.filter_map,List.length_map] at len
    have eq : (G.restrict f).adj i = G.adj (f i) ∘ f :=
      funext (Graph.restrict_adj G f i)
    exact (show (G.restrict f).degree i = G.degree (f i) from by
      simpa only [Graph.degree,eq] using len).trans ((real _).trans (degree i))
  · apply robust_relabel e.symm e e.symm_apply_apply e.apply_symm_apply _ rob
    intro i j edge
    rw [Graph.restrict_adj]
    change G.adj (e (e.symm i)) (e (e.symm j)) = true
    simpa using edge

/-- One call to the cyclic allocation lemma, expressed on degree lists. -/
theorem add_layer {xs ds : List Nat} {b : Nat} (old : ThreeConnectedRow xs)
    (pos : 0 < b) (len : xs.length = ds.length) (bound : ∀ d∈ds, d ≤ b)
    (mass : ds.sum = 3*b) :
    ThreeConnectedRow (List.zipWith (·+·) xs ds ++ List.replicate b 3) := by
  let d (i : Fin xs.length) := ds[i.val]'(by omega)
  have e : List.ofFn d = ds := by apply List.ext_getElem <;> simp [d,len]
  obtain ⟨four,G,row,rob⟩ := old
  obtain ⟨H,hr,_,hdeg,hnew⟩ := extend_graph G rob b pos d
    (fun i => bound _ (List.getElem_mem _)) (by rw [e,mass])
  have l : (List.zipWith (·+·) xs ds).length = xs.length := by simp [len]
  let ys := List.zipWith (·+·) xs ds ++ List.replicate b 3
  have size : ys.length = xs.length+b := by simp [ys,l,len]
  have aux {n} (same : n=ys.length) (g : Graph n) (row : ∀ i : Fin n,
      g.degree i = ys[i.val]'(by omega)) (ok : Robust (fun i j => g.adj i j = true)) :
      ThreeConnectedRow ys := by
    subst n
    exact ⟨by omega,g,row,ok⟩
  apply aux size.symm H _ hr
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro u
    rw [hdeg,row]
    dsimp only [ys,d,Fin.val_castAdd]
    rw [List.getElem_append_left (by omega),List.getElem_zipWith]
    rfl
  · intro j
    rw [hnew]
    dsimp only [ys,Fin.val_natAdd]
    rw [List.getElem_append_right (by omega),List.getElem_replicate]

private theorem base_lookup (m v : Nat) (hm : 0 < m) (hv : v < 4*m+3) :
    (skeletonBase m)[v]? = some (min 3 v + min 3 (4*m+2-v)) := by
  obtain ⟨t,rfl⟩ : ∃ t, m=t+1 := ⟨m-1,by omega⟩
  by_cases h : v < 3
  · have : v=0 ∨ v=1 ∨ v=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [skeletonBase] <;> omega
  · obtain ⟨j,rfl⟩ : ∃ j, v=j+3 := ⟨v-3,by omega⟩
    change ((List.replicate (4*t+1) 6) ++ [5,4,3])[j]? = _
    rw [List.getElem?_append]
    simp only [List.length_replicate]
    split
    · rename_i hj
      simp [hj]; omega
    · rename_i hj
      have : j-(4*t+1)=0 ∨ j-(4*t+1)=1 ∨ j-(4*t+1)=2 := by omega
      rcases this with h'|h'|h' <;> rw [h'] <;> simp <;> omega

private theorem base_len (m : Nat) : (skeletonBase m).length = 4*m+3 := by
  cases m <;> simp [skeletonBase]; omega

private theorem base (m : Nat) (hm : 0 < m) : ThreeConnectedRow (skeletonBase m) := by
  let k := 4*m-1
  have hk : k+4 = 4*m+3 := by dsimp [k]; omega
  apply StackedGraph.from_stacked (by rw [base_len]; omega) (cube_stacked k)
  · intro v; rw [cube_vertices,base_len,hk]
  intro i
  have hv : i.val < 4*m+3 := (base_len m) ▸ i.isLt
  have h := base_lookup m i.val hm hv
  rw [List.getElem?_eq_getElem i.isLt] at h
  rw [cube_degree _ _ (by omega),show k+3=4*m+2 by omega]
  exact (Option.some.inj h).symm

/-- The three charged corners of every bin face. -/
private def charge (d : Nat) : Nat → List Nat
  | 0 => [0,0,0]
  | m+1 => [d,d,0,d] ++ charge d m

private theorem charge_len (d m : Nat) : (charge d m).length = 4*m+3 := by
  induction m with
  | zero => rfl
  | succ _ ih => simp [charge,ih]; omega

private theorem charge_sum (d m : Nat) : (charge d m).sum = 3*m*d := by
  induction m with
  | zero => simp [charge]
  | succ _ ih => simp [charge,ih]; ring

private theorem charge_le (d m : Nat) : ∀ x ∈ charge d m, x ≤ d := by
  induction m with
  | zero => simp [charge]
  | succ _ ih => simpa [charge] using ih

private theorem charge_compose (x y m : Nat) :
    List.zipWith (·+·) (charge x m) (charge y m) = charge (x+y) m := by
  induction m with
  | zero => rfl
  | succ _ ih => simp [charge,ih]

private theorem add_charges (xs : List Nat) (x y m : Nat) :
    List.zipWith (·+·) (List.zipWith (·+·) xs (charge x m)) (charge y m) =
      List.zipWith (·+·) xs (charge (x+y) m) := by
  rw [←charge_compose]
  apply List.ext_getElem
  · simp only [List.length_zipWith,min_assoc]
  · intros; simp only [List.getElem_zipWith,Nat.add_assoc]

private theorem full_charge (m : Nat) : charge 4 m = bonus m := by
  induction m with
  | zero => rfl
  | succ _ ih => rw [charge,ih,bonus]

/-- The three batches use 1,2,1 incidences at each chosen skeleton corner.
No edge specification is needed for the three-connectivity promise. -/
theorem starts (m : Nat) (hm : 0 < m) :
    ThreeConnectedRow (core m ++ List.replicate m 9 ++ List.replicate (3*m) 4 ++
      List.replicate (3*m) 3) := by
  let head (d : Nat) := List.zipWith (·+·) (skeletonBase m) (charge d m)
  have len (d) : (head d).length = 4*m+3 := by simp [head,charge_len,base_len]
  have first : ThreeConnectedRow (head 1 ++ List.replicate m 3) :=
    add_layer (ds:=charge 1 m) (base m hm) hm (by rw [charge_len,base_len])
      (fun x hx => (charge_le _ _ x hx).trans hm) (by simp [charge_sum])
  have second : ThreeConnectedRow (head 3 ++ List.replicate m 6 ++ List.replicate (3*m) 3) := by
    have step := add_layer (b:=3*m) (ds:=charge 2 m ++ List.replicate m 3) first (by omega)
      (by simp [len,charge_len]) (by
        intro x h
        rcases List.mem_append.mp h with h|h
        · have := charge_le _ _ x h; omega
        · rw [List.eq_of_mem_replicate h]; omega)
      (by rw [List.sum_append,charge_sum,List.sum_replicate_nat]; omega)
    rw [List.zipWith_append ((len _).trans (charge_len _ _).symm),List.zipWith_replicate,
      min_self] at step
    unfold head at step
    rw [add_charges] at step
    exact step
  have last := add_layer (b:=3*m)
    (ds:=charge 1 m ++ List.replicate m 3 ++ List.replicate (3*m) 1) second (by omega)
    (by simp [len,charge_len]) (by
      intro x h
      simp only [List.mem_append,List.mem_replicate] at h
      rcases h with (h|⟨_,rfl⟩)|⟨_,rfl⟩
      · have := charge_le _ _ x h; omega
      all_goals omega)
    (by simp only [List.sum_append,charge_sum,List.sum_replicate_nat]; omega)
  rw [List.zipWith_append (by simp [len,charge_len]),
    List.zipWith_append ((len _).trans (charge_len _ _).symm),
    List.zipWith_replicate,min_self,List.zipWith_replicate,min_self] at last
  unfold head at last
  rw [
    add_charges,show 3+1=4 by rfl,full_charge] at last
  exact last

/-- Add a new neighbour of the degree-three vertex, one root and one item.
Only the two selected degrees change in the running data, and we save a four. -/
private theorem spend {x y : Nat} {L : List Nat}
    (old : ThreeConnectedRow (3::x::y::L)) :
    ThreeConnectedRow (3::(x+1)::(y+1)::4::L) := by
  have one := add_layer (b:=1) (ds:=1::1::1::List.replicate L.length 0)
    old (by decide) (by simp) (by simp) (by simp)
  have zero : List.zipWith (·+·) L (List.replicate L.length 0) = L := by
    apply List.ext_getElem <;> simp
  simp only [List.zipWith_cons_cons,zero,show 3+1=4 by decide,
    show List.replicate 1 3 = [3] by rfl] at one
  apply permute _ one
  have p : (4::(x+1)::(y+1)::L).Perm ((x+1)::(y+1)::4::L) :=
    (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  exact List.perm_middle.trans (.cons _ (by simpa only [List.append_nil] using p))

private abbrev Demands := List (Nat × Nat)
private def now (A : Demands) := A.map Prod.fst
private def finish (A : Demands) := A.map (fun p => p.1+p.2)
private def need (A : Demands) := (A.map Prod.snd).sum

private theorem done {A : Demands} (h : need A = 0) : finish A = now A := by
  apply List.map_congr_left
  intro p hp
  have := List.sum_eq_zero_iff.mp h p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩)
  simp [this]

private theorem advance {A : Demands} (h : 0 < need A) :
    ∃ (A' : Demands) (x : Nat) (L : List Nat),
      (now A).Perm (x::L) ∧ (now A').Perm ((x+1)::L) ∧
        finish A' = finish A ∧ need A' + 1 = need A := by
  have some : ∃ p∈A, p.2 ≠ 0 := by
    by_contra! none
    apply h.ne'
    apply List.sum_eq_zero_iff.mpr
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact none p hp
  obtain ⟨⟨x,y⟩,mem,ne⟩ := some
  obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp mem
  refine ⟨U ++ (x+1,y-1)::V,x,now U ++ now V,?_,?_,?_,?_⟩
  · simp only [now,List.map_append,List.map_cons]; exact List.perm_middle
  · simp only [now,List.map_append,List.map_cons]; exact List.perm_middle
  · change y ≠ 0 at ne
    simp only [finish,List.map_append,List.map_cons,show x+1+(y-1)=x+y by omega]
  · change y ≠ 0 at ne
    simp only [need,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega

private theorem pick {A B X Y L : List Nat} {x y : Nat}
    (p : A.Perm (x::X)) (q : B.Perm (y::Y)) :
    (3::(A++B++L)).Perm (3::x::y::(X++Y++L)) := by
  refine List.Perm.cons _ (((p.append q).append_right _).trans ?_)
  rw [List.append_assoc,List.cons_append,List.cons_append]
  rw [List.append_assoc]
  exact List.Perm.cons _ List.perm_middle

/-- A unit in one list can be paired with *any* unit in the other.
The proof needs only equality of total demand. -/
private theorem grow {n : Nat} (A B : Demands) (L : List Nat)
    (a : need A = n) (b : need B = n)
    (old : ThreeConnectedRow (3::(now A ++ now B ++ L))) :
    ThreeConnectedRow (3::(finish A ++ finish B ++ (List.replicate n 4 ++ L))) := by
  induction n generalizing A B L with
  | zero =>
    rw [done a,done b]
    exact old
  | succ n ih =>
    obtain ⟨U,x,X,hx,hx',fx,dx⟩ := advance (A:=A) (by omega)
    obtain ⟨V,y,Y,hy,hy',fy,dy⟩ := advance (A:=B) (by omega)
    have next := spend (permute (pick hx hy) old)
    have p : (4::(X++Y++L)).Perm (X++Y++4::L) := List.perm_middle.symm
    have moved := permute (p.cons _ |>.cons _ |>.cons _) next
    have grown := ih U V (4::L) (by omega) (by omega) (permute (pick hx' hy').symm moved)
    rw [fx,fy,show List.replicate (n+1) 4 = List.replicate n 4 ++ [4] by
      simpa using List.replicate_add n 1 4] at *
    simpa only [List.append_assoc,List.singleton_append] using grown

/-- Unconditional on the existence of a packing. Roots and items can be
filled independently because the promised witness need not be planar. -/
theorem connected (I : Instance) (h : Valid I) : ThreeConnectedRow (q I) := by
  let m := I.bins
  let n := 3*m + 4*mass I
  let A := I.weights.map (fun w => (4,1+4*w))
  let B := List.replicate m (9,3+4*I.capacity)
  let L := List.replicate (3*m-1) 3 ++ core m
  have pos : 0 < m := h.1
  have len : I.weights.length = 3*m := h.2.1
  have atotal : need A = n := by
    have sum (ws : List Nat) : (ws.map (fun w => 1+4*w)).sum = ws.length + 4*ws.sum := by
      induction ws with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
        omega
    unfold need A
    rw [List.map_map]
    change (I.weights.map (fun w => 1+4*w)).sum = n
    rw [sum,len,h.2.2.1]
    rfl
  have btotal : need B = n := by
    simp only [need,B,List.map_replicate,List.sum_replicate_nat,n,m,mass]
    ring
  have low : List.replicate (3*m) 3 = 3::List.replicate (3*m-1) 3 := by
    conv => lhs; rw [show 3*m = (3*m-1)+1 by omega]
    rw [List.replicate_succ]
  have cons (xs : List Nat) : ((3::xs) : Multiset Nat) = ({3} : Multiset Nat) + xs := rfl
  have old : ThreeConnectedRow (3::(now A ++ now B ++ L)) := by
    apply permute _ (starts m pos)
    have aeq : now A = List.replicate (3*m) 4 := by
      simp [now,A,Function.comp_def,List.map_const',len]
    have beq : now B = List.replicate m 9 := List.map_replicate
    rw [aeq,beq,low,←Multiset.coe_eq_coe]
    unfold L
    simp only [←Multiset.coe_add,cons]
    ac_rfl
  apply permute _ (grow A B L atotal btotal old)
  have aeq : finish A = I.weights.map (fun w => 5+4*w) := by
    simp only [finish,A,List.map_map]
    apply List.map_congr_left
    intro w _
    dsimp
    omega
  have beq : finish B = List.replicate m (12+4*I.capacity) := by
    simp only [finish,B,List.map_replicate]
    rw [←Nat.add_assoc]
  have split : List.replicate n 4 = List.replicate (3*m+2*mass I) 4 ++
      List.replicate (2*mass I) 4 := by
    rw [←List.replicate_add,show n=3*m+2*mass I+2*mass I by dsimp [n]; omega]
  rw [aeq,beq,split,q,show I.bins=m by rfl,low,←Multiset.coe_eq_coe]
  unfold L
  simp only [←Multiset.coe_add,cons]
  ac_rfl

end Recognition.RevisionConnectivity
