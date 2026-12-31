import HalfBound.Delay
import SparseBoundary.FanCone

/-!
# A graph witness for every trace and legal spending plan

The active triple is an extendable triangle. The degree multiset equation
is kept for every replacement of the three active degrees. This way
reordering the triangle or giving its vertices extra neighbours does not
disturb the account of the vertices already retired.
-/

namespace HalfBound
open SparseBoundary SparseBoundary.Graph

namespace Trace

private def Live (a b c : ℕ) (i j k : Bool) (m : Multiset ℕ) : Prop :=
  ∃ (n : ℕ) (w : Delay n) (x y z : Fin n),
    w.G.adj x y = true ∧ w.G.adj x z = true ∧ w.G.adj y z = true ∧
    (adjoinRow (triple x y z) w.G).Planar ∧
    (i = true → w.free x y) ∧ (j = true → w.free x z) ∧ (k = true → w.free y z) ∧
    w.d x = a ∧ w.d y = b ∧ w.d z = c ∧
    ∀ F : Fin n → ℕ, (∀ u, u≠x → u≠y → u≠z → F u = w.d u) →
      Finset.univ.val.map F + w.more = F x ::ₘ F y ::ₘ F z ::ₘ m

private theorem decomp (g : Fin (n+1) → ℕ) :
    Finset.univ.val.map g = g 0 ::ₘ Finset.univ.val.map (g ∘ Fin.succ) := by
  rw [Fin.univ_succ]
  simp [Function.comp_def]

private theorem begin_live : Live 2 2 2 true true true 0 := by
  let w := Delay.start _ (Fan.square_cone_planar 2)
  refine ⟨3,w,0,1,2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · decide +revert
  · apply stack_planar w.plane
    · decide +revert
    · decide +revert
    · decide +revert
    · exact ⟨2,by decide +revert⟩
  · exact fun _ => trivial
  · exact fun _ => trivial
  · exact fun _ => trivial
  · decide +revert
  · decide +revert
  · decide +revert
  · intro F _
    rw [decomp,decomp,decomp]
    simp [w,Delay.start]

variable {a b c : ℕ} {i j k : Bool} {m : Multiset ℕ}

private theorem Live.swapAB (l : Live a b c i j k m) :
    Live b a c i k j m := by
  obtain ⟨n,w,x,y,z,xy,xz,yz,st,fi,fj,fk,dx,dy,dz,ms⟩ := l
  refine ⟨n,w,y,x,z,(w.G.adj_comm _ _).trans xy,yz,xz,?_,
    fun e => w.symm _ _ (fi e),fk,fj,dy,dx,dz,?_⟩
  · have eq : triple y x z = triple x y z := by
      funext u; simp [triple,pairRow,Bool.or_comm]
    rwa [eq]
  · intro F h
    rw [ms F (fun u X Y Z => h u Y X Z)]
    exact Multiset.cons_swap _ _ _

private theorem Live.rotate (l : Live a b c i j k m) :
    Live c a b j k i m := by
  obtain ⟨n,w,x,y,z,xy,xz,yz,st,fi,fj,fk,dx,dy,dz,ms⟩ := l
  refine ⟨n,w,z,x,y,(w.G.adj_comm _ _).trans xz,(w.G.adj_comm _ _).trans yz,xy,?_,
    fun e => w.symm _ _ (fj e),fun e => w.symm _ _ (fk e),fi,dz,dx,dy,?_⟩
  · have eq : triple z x y = triple x y z := by
      funext u; simp [triple,pairRow,Bool.or_comm,Bool.or_left_comm]
    rwa [eq]
  · intro F h
    rw [ms F (fun u X Y Z => h u Z X Y),Multiset.cons_swap (F y) (F z),
      Multiset.cons_swap (F x) (F z)]

private theorem Live.payAB (l : Live a b c true j k m)
    (q : Pay) (ok : q.valid) (flag : Bool) :
    Live (a+q.gain flag) (b+q.gain flag) c false j k (m+q.rest flag) := by
  obtain ⟨n,w,x,y,z,xy,xz,yz,st,fi,fj,fk,dx,dy,dz,ms⟩ := l
  have X : z ≠ x := by rintro rfl; simp at xz
  have Y : z ≠ y := by rintro rfl; simp at yz
  let v := w.pay xy (fi rfl) q ok flag
  refine ⟨n,v,x,y,z,xy,xz,yz,st,by simp,?_,?_,?_,?_,?_,?_⟩
  · exact fun e => ⟨fj e,by simp [X,Y]⟩
  · exact fun e => ⟨fk e,by simp [X,Y]⟩
  · simp [v,Delay.pay,dx]
  · simp [v,Delay.pay,dy]
  · simp [v,Delay.pay,dz,X,Y]
  · intro F h
    have hh (u) (X : u≠x) (Y : u≠y) (Z : u≠z) : F u=w.d u := by
      simpa [v,Delay.pay,X,Y] using h u X Y Z
    change _ + (w.more + q.rest flag) = _
    rw [← add_assoc, ms F hh]
    simp only [Multiset.cons_add]

private theorem Live.payAC (l : Live a b c i true k m)
    (q : Pay) (ok : q.valid) (flag : Bool) :
    Live (a+q.gain flag) b (c+q.gain flag) i false k (m+q.rest flag) :=
  (l.rotate.payAB q ok flag).rotate.rotate

private theorem Live.payBC (l : Live a b c i j true m)
    (q : Pay) (ok : q.valid) (flag : Bool) :
    Live a (b+q.gain flag) (c+q.gain flag) i j false (m+q.rest flag) :=
  (l.swapAB.payAC q ok flag).swapAB

/-- Grow the triangle and optionally reserve a payment on the edge from
the retiring vertex to the new vertex. -/
private theorem Live.cross (l : Live a b c i j k m)
    (q : Pay) (ok : q.valid) :
    Live (b+1) (c+1) (3+q.gain true) k true true
      ((a+1+q.gain true)::ₘ(m+q.rest true)) := by
  obtain ⟨n,w,x,y,z,xy,xz,yz,st,_,_,fk,dx,dy,dz,ms⟩ := l
  have Y : y ≠ x := by rintro rfl; simp at xy
  have Z : z ≠ x := by rintro rfl; simp at xz
  let v := w.add (triple x y z) st
  have u : v.G.adj x.succ 0 = true := by simp [v, Delay.add, incident, triple, pairRow]
  have r : v.G.adj y.succ z.succ = true := by simp [v, Delay.add, incident, yz]
  have s : v.G.adj y.succ 0 = true := by simp [v, Delay.add, incident, triple, pairRow]
  have t : v.G.adj z.succ 0 = true := by simp [v, Delay.add, incident, triple, pairRow]
  let h := v.pay u (by simp [v,Delay.add,fresh]) q ok true
  refine ⟨n+1,h,y.succ,z.succ,0,r,s,t,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply stack_planar st r s t
    refine ⟨x.succ, ?_⟩
    intro p
    refine Fin.cases ?_ (fun i => ?_) p
    · simp
    · simp [incident,triple,pairRow]; grind
  · intro e
    exact ⟨fk e,by simp⟩
  · exact fun _ => ⟨by trivial, by simp [Y]⟩
  · exact fun _ => ⟨by trivial, by simp [Z]⟩
  · simp [h,v,Delay.pay,Delay.add,dy,Y,triple,pairRow]
  · simp [h,v,Delay.pay,Delay.add,dz,Z,triple,pairRow]
  · simp [h,v,Delay.pay,Delay.add,stack_new xy xz yz]
  · intro F pres
    have old (i) (X : i≠x) (Y : i≠y) (Z : i≠z) : (F ∘ Fin.succ) i = w.d i := by
      have e := pres i.succ (by simp [Y]) (by simp [Z]) (Fin.succ_ne_zero _)
      simpa [h,v,Delay.pay,Delay.add,triple,pairRow,X,Y,Z,beq_eq_false_iff_ne.mpr X,
        beq_eq_false_iff_ne.mpr Y, beq_eq_false_iff_ne.mpr Z] using e
    have stop : F x.succ = a+1+q.gain true := by
      have e := pres x.succ (by simp [Y.symm]) (by simp [Z.symm]) (Fin.succ_ne_zero _)
      simpa [h,v,Delay.pay,Delay.add,triple,pairRow,dx] using e
    change _ + (w.more + q.rest true) = _
    rw [decomp,Multiset.cons_add,← add_assoc,ms _ old]
    simp only [Function.comp_apply,Multiset.cons_add,stop]
    rw [Multiset.cons_swap (a+1+_) (F y.succ),Multiset.cons_swap (a+1+_) (F z.succ),
        Multiset.cons_swap (F 0) (F y.succ),Multiset.cons_swap (F 0) (F z.succ)]

private theorem Live.grow (l : Live a b c i j k m) :
    Live (b+1) (c+1) 3 k true true ((a+1)::ₘm) := by
  let zero : Pay := ⟨0,0,false,0,0⟩
  have g : zero.gain true = 0 := rfl
  have r : zero.rest true = 0 := by
    simp [zero, Pay.rest, Pay.twos, Pay.extra, Pay.threes, Pay.fives, extrasD]
  simpa only [g,r,add_zero] using l.cross zero rfl

/-- Keep the older two corners, repeatedly retiring the newest. Each
one, of degree three before it is retired, gains exactly one neighbour. -/
private theorem Live.run (l : Live a b 3 i true true m) (r : ℕ) :
    Live (a+r) (b+r) 3 i true true (m+Multiset.replicate r 4) := by
  induction r with
  | zero => simpa using l
  | succ r ih =>
    simpa only [Nat.add_succ, Multiset.replicate_succ,Multiset.add_cons] using ih.rotate.grow

private theorem Live.strip (l : Live a b c i j true m) (q : Pay) (ok : q.valid) :
    Live (b+1+q.units false) (c+1+q.units false) 3 false true true
      ((a+1)::ₘ(m+extrasD q.threes q.four q.fives (q.twos false))) := by
  have gain : q.four + q.gain false = q.units false := by
    simp only [Pay.gain,Pay.units,Bool.false_eq_true,ite_false]; omega
  have cost : Multiset.replicate q.four 4 + q.rest false =
      extrasD q.threes q.four q.fives (q.twos false) := by
    simp [Pay.rest,extrasD,add_comm,add_left_comm,add_assoc]
  have h := (l.grow.run q.four).payAB q ok false
  rw [Nat.add_assoc _ q.four, Nat.add_assoc _ q.four, gain, add_assoc _ _ (q.rest false), cost,
    Multiset.cons_add] at h
  exact h

private theorem spend_step {A B C T A' B' C' T' : ℕ} (q : Pay) (f : Bool)
    (hA : q.threes + A' = A) (hB : q.four + B' = B)
    (hC : q.fives + C' = C) (hT : q.twos f + T' = T) (t : Multiset ℕ) :
    (t + extrasD A' B' C' T') + extrasD q.threes q.four q.fives (q.twos f)
      = t + extrasD A B C T := by
  rw [← hA, ← hB, ← hC, ← hT]
  simp [extrasD,Multiset.replicate_add, add_comm, add_left_comm, add_assoc]

private theorem spend_head {s : Slots} {flag : Bool} {w A B C T : ℕ}
    (sp : Spend ((flag,w)::s) A B C T) :
    ∃ (q : Pay) (A' B' C' T' : ℕ), q.valid ∧ Spend s A' B' C' T' ∧ q.units flag = w ∧
      ∀ t, (t + extrasD A' B' C' T') + extrasD q.threes q.four q.fives (q.twos flag)
        = t + extrasD A B C T := by
  generalize e : (flag,w) = head at sp
  cases sp with
  | cons f q valid rest =>
    simp at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨q,_,_,_,_,valid,rest,rfl,spend_step q flag rfl rfl rfl rfl⟩

private theorem live {t : Multiset ℕ} {s : Slots} {A B C T : ℕ}
    (tr : Trace a b c i j k t s) (sp : Spend s A B C T) :
    Live a b c i j k (t + extrasD A B C T) := by
  induction tr generalizing A B C T with
  | start =>
    cases sp
    simpa [extrasD] using begin_live
  | swap _ ih => exact (ih sp).swapAB
  | ab _ _ ih =>
    obtain ⟨q,_,_,_,_,ok,rest,rfl,eq⟩ := spend_head sp
    have hyp := (ih rest).payAB q ok true
    simpa only [Pay.gain,Pay.rest,ite_true,Nat.sub_zero,eq] using hyp
  | ac _ _ ih =>
    obtain ⟨q,_,_,_,_,ok,rest,rfl,eq⟩ := spend_head sp
    have hyp := (ih rest).payAC q ok true
    simpa only [Pay.gain,Pay.rest,ite_true,Nat.sub_zero,eq] using hyp
  | bc _ _ ih =>
    obtain ⟨q,_,_,_,_,ok,rest,rfl,eq⟩ := spend_head sp
    have hyp := (ih rest).payBC q ok true
    simpa only [Pay.gain,Pay.rest,ite_true,Nat.sub_zero,eq] using hyp
  | grow _ ih =>
    rw [Multiset.cons_add]
    exact (ih sp).grow
  | cross _ _ ih =>
    obtain ⟨q,_,_,_,_,ok,rest,rfl,eq⟩ := spend_head sp
    have hyp := (ih rest).cross q ok
    rw [Multiset.cons_add]
    simpa only [Pay.gain,Pay.rest,ite_true,Nat.sub_zero,eq] using hyp
  | strip _ _ ih =>
    obtain ⟨q,_,_,_,_,ok,rest,rfl,eq⟩ := spend_head sp
    rw [Multiset.cons_add]
    simpa only [eq] using (ih rest).strip q ok

/-- The three active vertices and every retired degree appear exactly
once. The remaining vertices are precisely those counted by the plan. -/
theorem sound {t : Multiset ℕ} {s : Slots} {A B C T : ℕ}
    (tr : Trace a b c i j k t s) (sp : Spend s A B C T) :
    Delivers ((a::ₘb::ₘc::ₘt) + extrasD A B C T) := by
  obtain ⟨n,w,_,_,_,_,_,_,_,_,_,_,da,db,dc,h⟩ := live tr sp
  exact ⟨n,w,by rw [h _ (fun _ _ _ _ => rfl), da, db, dc]; simp only [Multiset.cons_add]⟩

end Trace
end HalfBound
