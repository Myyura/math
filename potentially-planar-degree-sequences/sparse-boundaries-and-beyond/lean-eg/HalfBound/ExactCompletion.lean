import HalfBound.ExactMiddle
import HalfBound.ExactWitness

/-! Complete the parity-adjusted allocation by attaching a residual apex
drawing, taking a disjoint union, and inserting the missing fours. -/
namespace HalfBound
open SparseBoundary Multiset PlanarDegreeSequences PlanarDegreeSequences.Spectrum
open private middle_core from HalfBound.ExactMiddle
open private petal_apex from HalfBound.BetterCone
open private all_fours from HalfBound.BetterLow

set_option maxHeartbeats 1200000

private theorem payment {d f t : ℕ}
    (choice : (f=0 ∧ t=2*d) ∨ (3≤d ∧ f=d-1 ∧ t=4) ∨ (1≤d ∧ f=6 ∧ t=2*d-2)) :
    Planaric (2*d::(List.replicate (2*f) 5 ++ List.replicate t 2)) := by
  rcases choice with ⟨rfl,rfl⟩ | ⟨hd,rfl,rfl⟩ | ⟨hd,rfl,rfl⟩
  · exact petal_apex _ (by omega)
  · rw [show 2*(d-1)=2*d-2 by omega]
    exact cone _ (by omega) (by omega)
  · have g := planaric_petals fiveSeed (d-1)
    rw [show 2*(d-1)=2*d-2 by omega,show 2+(2*d-2)=2*d by omega] at g
    exact (planaric_perm (List.perm_append_comm.cons _)).mp g

/-- If any fours remain, use all but one of the unused twos for
subdivision first. Three of the twos then suffice for the insertion
lemma, which uses just the last one. -/
private theorem reinsert {m : Multiset ℕ} {v u b G : ℕ} (pos : 0<v) (large : 4≤G)
    (budget : u + (if 0<b then 1 else 0) ≤ G)
    (g : MPlan ((v::ₘm) + Multiset.replicate u 2)) :
    MPlan (Multiset.replicate G 2 + ((v::ₘm) + Multiset.replicate b 4)) := by
  have p : Planaric (List.replicate u 2 ++ (v::m.toList)) := by
    apply g.out
    rw [← Multiset.coe_add,Multiset.coe_replicate,add_comm]
    change v ::ₘ (m.toList : Multiset ℕ) + _ = _
    rw [Multiset.coe_toList]
  have pad (n : ℕ) (room : u ≤ n) :
      Planaric (List.replicate n 2 ++ (v::m.toList)) := by
    have q := planaric_add_twos p ⟨v,by simp,pos⟩ (n-u)
    rwa [← List.append_assoc, ← List.replicate_add,Nat.sub_add_cancel room] at q
  by_cases small : b=0
  · subst b
    refine ⟨_,?_,pad G (by omega)⟩
    rw [← Multiset.coe_add,Multiset.coe_replicate,Multiset.replicate_zero,add_zero]
    change _ + v ::ₘ (m.toList : Multiset ℕ) = _
    rw [Multiset.coe_toList]
  · have q := pad (G-1) (by simp [Nat.pos_of_ne_zero small] at budget; omega)
    rw [show G-1=3+(G-4) by omega,List.replicate_add,List.append_assoc] at q
    refine ⟨_,?_,all_fours q b⟩
    rw [← Multiset.coe_add,← Multiset.coe_add,← Multiset.coe_add,
      Multiset.coe_replicate, Multiset.coe_replicate, Multiset.coe_replicate,
      show Multiset.replicate G 2 = Multiset.replicate 4 2 + Multiset.replicate (G-4) 2 by
        rw [← Multiset.replicate_add]; congr 1; omega]
    have eq : ((v::m.toList : List ℕ) : Multiset ℕ) = v ::ₘ m :=
      congrArg (Multiset.cons v) (Multiset.coe_toList m)
    rw [eq]
    ac_rfl

private theorem upper_of_completion {h : List ℕ} {k : ℕ}
    (g : MPlan (Multiset.replicate k 2 + (h : Multiset ℕ))) : T h ≤ k := by
  have plan : Planaric (List.replicate k 2 ++ h) := by
    apply g.out
    rw [← Multiset.coe_add,Multiset.coe_replicate]
  apply Nat.sInf_le (s:={t : ℕ | Budget.Feasible h 0 t})
  change Budget.Feasible h 0 k
  simpa [Budget.Feasible] using plan

theorem finish_mixed {h : List ℕ} {v x y d w f t r B j l C T q : ℕ} {s : Multiset ℕ}
    (hp : 32 ≤ h.length) (core : ∀ x ∈ h, 3 ≤ x)
    (base : MPlan ((v::ₘs) + extrasD (2*(x-l)) (h.count 4-w+B) (10*q+2*r) T))
    (eq : (h : Multiset ℕ)=((v+2*d)::ₘs) + extrasD (2*x) (h.count 4) (2*y) 0)
    (hl : l≤x) (hw : w≤h.count 4) (hB : B≤w) (hy : y=f+5*q+r+j)
    (low : MPlan (extrasD (2*l) 0 (2*j) C))
    (budget : T+t+C+(if B<w then 1 else 0) ≤ (h.length-4)/2)
    (apex : (f=0 ∧ t=2*d) ∨ (3≤d ∧ f=d-1 ∧ t=4) ∨ (1≤d ∧ f=6 ∧ t=2*d-2)) :
    HalfBound.T h ≤ (h.length-4)/2 := by
  have atV : 0 < v+2*d := by
    have mem : v+2*d ∈ h := by
      apply Multiset.mem_coe.mp
      rw [eq]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_self _ _))
    have := core _ mem
    omega
  have raised :
      MPlan (((v+2*d)::ₘs) + extrasD (2*(x-l)) (h.count 4-w+B) (10*q+2*r+2*f) (T+t)) := by
    have cast (a : ℕ) : ((a::s.toList : List ℕ) : Multiset ℕ) = a ::ₘ s :=
      congrArg (Multiset.cons a) (Multiset.coe_toList s)
    rw [← cast] at base ⊢
    exact raise_apex base (payment apex)
  have combined :
      MPlan (((v+2*d)::ₘ(s + extrasD (2*x) (h.count 4-w+B) (2*y) 0)) +
          Multiset.replicate (T+t+C) 2) := by
    convert raised.append low using 1
    rw [← Multiset.cons_add]
    unfold extrasD
    rw [show 2*x=2*(x-l)+2*l by omega,
        show 2*y=10*q+2*r+2*f+2*j by omega,
        Multiset.replicate_add (2*(x-l)),Multiset.replicate_add (10*q+2*r+2*f),
        Multiset.replicate_add (T+t)]
    simp only [Multiset.replicate_zero,add_zero]
    ac_rfl
  have plan := reinsert (G:=(h.length-4)/2) (b:=w-B) atV (by omega)
    (by simpa only [show 0 < w-B ↔ B<w by omega] using budget) combined
  apply upper_of_completion
  convert plan using 1
  rw [eq, ← Multiset.cons_add]
  unfold extrasD
  rw [show Multiset.replicate (h.count 4) 4 =
        Multiset.replicate (h.count 4-w+B) 4 + Multiset.replicate (w-B) 4 by
          rw [← Multiset.replicate_add]; congr 1; omega]
  ac_rfl

theorem exact_middle_positive {h : List ℕ} (hp : 32 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    1 ≤ h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) := by
  obtain ⟨t,x,y,_,n,vol,hx,hy,_,_⟩ := middle_core core sum hg
  by_contra! bad
  have z : t=0 := Multiset.card_eq_zero.mp (by omega)
  rw [z,Multiset.sum_zero,Multiset.card_zero] at vol
  omega

theorem exact_middle_pair_bound {h : List ℕ} (hp : 32 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (two : h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) = 2) :
    h.count 3/2 ≤ h.count 5/2+1 := by
  obtain ⟨v,x,y,d,eq,_,vol,_,size,hx,hy⟩ := exact_middle_pair hp core sum hg two
  have inH : v+2*d ∈ h := by
    apply Multiset.mem_coe.mp
    rw [eq]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_self _ _))
  have := graphic_degree_lt hg _ inH
  omega

theorem exact_middle_three {h : List ℕ} (_hp : 32 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (three : h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) = 3)
    (b : h.count 4=0) (c : h.count 5/2=0) : h.Perm (symmetric h.length) := by
  obtain ⟨t,x,y,eq,n,vol,hx,hy,lo,_⟩ := middle_core core sum hg
  have card : t.card=3 := by omega
  have len : t.toList.length=3 := by simpa using card
  have base : (t.toList : Multiset ℕ) = t := Multiset.coe_toList _
  generalize t.toList = r at len base
  rw [card,←base,Multiset.sum_coe] at vol
  rw [←base] at eq lo
  match r with
  | [a,u,v] =>
    simp at vol lo
    apply Multiset.coe_eq_coe.mp
    rw [eq,b,show 2*y=0 by omega,show 2*x=h.length-3 by omega,
        show a=h.length-1 by omega,show u=h.length-1 by omega,show v=h.length-1 by omega]
    simp [symmetric,extrasD,-Multiset.cons_coe,Multiset.coe_replicate,Multiset.cons_add]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

/-- For one remaining vertex the degree cap leaves at most six incidences
beyond the number of available fives. Eight twos at the apex and four
in a separate low component suffice. -/
theorem exact_middle_one {h : List ℕ} (hp : 32 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (one : h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) = 1) :
    T h ≤ (h.length-4)/2 := by
  obtain ⟨s,x,y,eq,n,vol,hx,hy,lo,_⟩ := middle_core core sum hg
  have card : s.card=1 := by omega
  obtain ⟨v,rfl⟩ := Multiset.card_eq_one.mp card
  have cap := (lo v (by simp)).2
  rw [card,Multiset.sum_singleton] at vol
  obtain ⟨f,t,le,_,_,even,cost,_,_,_,_,ap⟩ :=
    better_apex (D:=v) (c:=2*y) (by omega) (by omega)
  have low := better_low 4 (2*x) (h.count 4) (2*y-f) (by decide) (by omega)
  have plan : MPlan (Multiset.replicate (t+4) 2 + (h : Multiset ℕ)) := by
    refine ⟨_,?_,planaric_append ap low⟩
    have cast (d : List ℕ) : ((v::d : List ℕ) : Multiset ℕ) = {v} + (d : Multiset ℕ) :=
      (Multiset.singleton_add v (d : Multiset ℕ)).symm
    rw [eq,← Multiset.coe_add,cast]
    simp only [← Multiset.coe_add,Multiset.coe_replicate,extrasD,Multiset.replicate_zero,add_zero]
    rw [Multiset.replicate_add t,
      show Multiset.replicate (2*y) 5 =
        Multiset.replicate f 5 + Multiset.replicate (2*y-f) 5 by
          rw [← Multiset.replicate_add,Nat.add_sub_of_le le]]
    ac_rfl
  have ub := upper_of_completion plan
  omega

end HalfBound
