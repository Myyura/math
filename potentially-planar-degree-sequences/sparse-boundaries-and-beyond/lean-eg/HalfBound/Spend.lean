import HalfBound.Shared
/-! Allocation of low degrees to edge slots. The proof separates the use
of fours, the optional use of fives and the placement of pairs of threes.
It is independent of the eventual embedding of the local gadgets. -/
namespace HalfBound

private theorem cons_at {s : List (Bool × ℕ)} {A B C T A' B' C' T' : ℕ}
    {flag : Bool} {k : ℕ} (q : Pay) (ok : q.valid) (rest : Spend s A B C T)
    (hu : q.units flag = k) (ha : q.threes+A=A') (hb : q.four+B=B')
    (hc : q.fives+C=C') (ht : q.twos flag+T=T') :
    Spend ((flag,k)::s) A' B' C' T' := by
  rw [← hu,← ha,← hb,← hc,← ht]
  exact .cons flag q ok rest

private theorem split_at {s : List (Bool × ℕ)} {A C T : ℕ} {flag : Bool} {k : ℕ}
    (sp : Spend ((flag,k)::s) A 0 C T) :
    ∃ (q : Pay) (a c t : ℕ), Spend s a 0 c t ∧ q.valid ∧ q.four = 0 ∧ q.units flag = k ∧
      q.threes+a=A ∧ q.fives+c=C ∧ q.twos flag+t=T := by
  generalize h : 0 = B at sp
  cases sp with
  | cons flag q ok rest =>
    have hz := Nat.add_eq_zero_iff.mp h.symm
    rw [← h]
    exact ⟨q,_,_,_,hz.2 ▸ rest,ok,hz.1,rfl,rfl,rfl,rfl⟩

private theorem units_cons (s : List (Bool × ℕ)) (f : Bool) (k : ℕ) :
    units ((f,k)::s) = k + units s := by simp [units]

private theorem extras_cons (s : List (Bool × ℕ)) (f : Bool) (k : ℕ) :
    extras ((f,k)::s) = f.toNat + extras s := by
  cases f <;> simp [extras,Nat.add_comm]

/-- Allocate a strip of fours, leaving one unit free at a special slot
if using a nonempty strip. Skip special slots of size at most three
so that each completed special strip spends at least three fours. -/
private theorem strip (f : Bool) (k b : ℕ) :
    ∃ m e r : ℕ, m ≤ b ∧ e ≤ f.toNat ∧ k = m + e + r ∧
      (m < b → 2*e + r ≤ 3*f.toNat ∧ 3*e ≤ m) ∧
      e = (if f = true ∧ m ≠ 0 then 1 else 0) := by
  cases f
  · refine ⟨min k b,0,k-min k b,?_⟩
    simp; omega
  · by_cases small : k ≤ 3
    · exact ⟨0,0,k,by omega,by decide,by omega,fun _ => ⟨by simpa using small,by decide⟩,by simp⟩
    let m := min (k-1) b
    refine ⟨m,if m ≠ 0 then 1 else 0,k-m-(if m ≠ 0 then 1 else 0),?_⟩
    simp only [m, Bool.toNat_true, true_and]
    by_cases hm : m = 0
    · dsimp only [m] at hm; simp only [hm,ne_eq,not_true_eq_false,ite_false]; simp only [and_true]; omega
    · dsimp only [m] at hm; simp only [ite_eq_left hm]; simp only [and_true]; omega

/-- All but the last special strip consume at least three fours.
If any fours remain, paying the leftover units with twos costs at most
three twos per special slot, including the ends of the strips. -/
private theorem use_fours (s : List (Bool × ℕ)) (b : ℕ) :
    ∃ r B E, r.length = s.length ∧ B ≤ b ∧ E ≤ extras s ∧ E ≤ B ∧ 3*E ≤ B+2 ∧
      units s = units r + B + E ∧ (B < b → 2*E + units r ≤ 3*extras s) ∧
      ∀ A C T, Spend r A 0 C T → Spend s A B C (2*E+T) := by
  induction s generalizing b with
  | nil =>
    exact ⟨[],0,0,rfl,by omega,by decide,by decide,by decide,rfl,fun _ => by decide,fun _ _ _ h => by simpa⟩
  | cons head s ih =>
    obtain ⟨f,k⟩ := head
    obtain ⟨m,e,v,hm,he,hk,hv,eq⟩ := strip f k b
    obtain ⟨r,B,E,rl,Bb,Ee,EB,three,ru,rem,ih⟩ := ih (b-m)
    have count : 3*(e+E) ≤ m+B+2 := by
      by_cases full : m < b
      · have := hv full; omega
      · split at eq <;> omega
    rw [units_cons,extras_cons]
    refine ⟨(f,v)::r,m+B,e+E,by simp [rl],by omega,by omega,by omega,count,?_,?_,?_⟩
    · rw [units_cons]; omega
    · intro left
      have hh := hv (by omega)
      have hr := rem (by omega)
      rw [units_cons]; omega
    · intro A C T sp
      obtain ⟨q,a,c,t,rest,ok,four,qu,qa,qc,qt⟩ := split_at sp
      let p := {q with four := m}
      have old : q.extra f = 0 := by simp [Pay.extra,four]
      have new : p.extra f = e := eq.symm
      apply cons_at p ok (ih a c t rest)
      · simp only [Pay.units,old,new] at qu ⊢
        simp only [p]; omega
      · exact qa
      · rfl
      · exact qc
      · simp only [Pay.twos,old,new] at qt ⊢
        simp only [p]; omega

private theorem just_twos (s : List (Bool × ℕ)) : Spend s 0 0 0 (units s) := by
  induction s with
  | nil => exact .nil
  | cons head s ih =>
    obtain ⟨f,k⟩ := head
    apply cons_at ⟨0,0,false,0,k⟩ rfl ih <;>
      simp [Pay.threes,Pay.fives,Pay.twos,Pay.units,Pay.extra,units_cons]

/-- Two threes pay for two units. An odd leftover can be paid by a second
kind of pair with gain one. If some units remain, either all available
pairs supplied two units each or the loss to odd slots is at most one
per slot. -/
private theorem use_threes (s : List (Bool × ℕ)) (m : ℕ) :
    ∃ A T, Spend s A 0 0 T ∧ A ≤ 2*m ∧ T ≤ units s ∧ (T = 0 ∨ A = 2*m) ∧
      (A+T ≤ units s ∨ A+2*T ≤ units s + s.length) := by
  induction s generalizing m with
  | nil => exact ⟨0,0,.nil,by omega,by decide,Or.inl rfl,Or.inl (by decide)⟩
  | cons head s ih =>
    obtain ⟨f,k⟩ := head
    rw [units_cons,List.length_cons]
    by_cases all : 2*m ≤ k
    · refine ⟨2*m,k-2*m+units s,?_,by omega,by omega,Or.inr rfl,Or.inl (by omega)⟩
      apply cons_at ⟨0,m,false,0,k-2*m⟩ rfl (just_twos s) <;>
        simp [Pay.threes,Pay.fives,Pay.twos,Pay.units,Pay.extra]; omega
    obtain ⟨A,T,rest,Ab,Tb,used,loss⟩ := ih (m-k/2)
    by_cases one : k%2 = 1 ∧ A+2 ≤ 2*(m-k/2)
    · refine ⟨2*(k/2+1)+A,T,?_,by omega,by omega,Or.inl (by omega),Or.inr (by omega)⟩
      apply cons_at ⟨0,k/2,true,0,0⟩ rfl rest <;>
        simp [Pay.threes,Pay.fives,Pay.twos,Pay.units,Pay.extra]; omega
    have even : A%2 = 0 := by
      -- All three-degree vertices are spent in pairs.
      suffices ∀ (r : List (Bool × ℕ)) (a b c t : ℕ), Spend r a b c t → a%2 = 0 by
        exact this _ _ _ _ _ rest
      intro r a b c t hr
      induction hr with
      | nil => rfl
      | cons _ _ _ _ hi => unfold Pay.threes; omega
    refine ⟨2*(k/2)+A,k%2+T,?_,by omega,by omega,by omega,by omega⟩
    apply cons_at ⟨0,k/2,false,0,k%2⟩ rfl rest <;>
      simp [Pay.threes,Pay.fives,Pay.twos,Pay.units,Pay.extra]; omega


private theorem pair_capacity {s : List (Bool × ℕ)} {A B C T : ℕ}
    (pay : Spend s A B C T) : A + 2*T ≤ 2*units s + 2*B := by
  induction pay with
  | nil => exact le_rfl
  | cons flag q ok rest ih =>
    have he : q.extra flag ≤ q.four := by unfold Pay.extra; split <;> omega
    rw [units_cons]
    unfold Pay.threes Pay.twos Pay.units
    omega

/-- After the threes have been placed, buy pairs of the remaining
units. Each pair takes one subdivided icosahedron at each endpoint.
Either less than a pair's price is left, or each slot has at most
one unpaired unit. -/
private theorem replace_pairs {s : List (Bool × ℕ)} {A T : ℕ}
    (pay : Spend s A 0 0 T) (c : ℕ) :
    ∃ N R, Spend s A 0 (12*N) R ∧ N+R=T ∧ 12*N ≤ c ∧
      (c ≤ 12*N+23 ∨ R ≤ s.length) := by
  induction s generalizing A T c with
  | nil =>
    cases pay
    exact ⟨0,0,.nil,rfl,by omega,Or.inr le_rfl⟩
  | cons head s ih =>
    obtain ⟨flag,k⟩ := head
    obtain ⟨q,a,y,t,rest,ok,four,qu,qa,qc,qt⟩ := split_at pay
    unfold Pay.fives at qc
    have qz : q.cone = 0 := by omega
    have yz : y = 0 := by omega
    subst y
    let n := 2 * min (q.two/2) (c/24)
    have lim : n ≤ q.two ∧ 12*n ≤ c ∧ n%2 = 0 ∧
        (c ≤ 12*n+23 ∨ q.two ≤ n+1) := by unfold n; omega
    obtain ⟨N,R,tail,sum,cost,last⟩ := ih rest (c-12*n)
    let p := {q with cone := n, two := q.two-n}
    have free : q.extra flag = 0 := by simp [Pay.extra,four]
    unfold Pay.twos at qt
    rw [free] at qt
    refine ⟨n+N,q.two-n+R,?_,by omega,by omega,by simp only [List.length_cons]; omega⟩
    apply cons_at p lim.2.2.1 tail
    · simp only [p,Pay.units,Pay.extra,qz] at qu ⊢
      omega
    · exact qa
    · exact Nat.add_eq_zero_iff.mpr ⟨four,rfl⟩
    · simp only [p,Pay.fives]; omega
    · simp [p,Pay.twos,Pay.extra,four]

/-- Either the strips and the remaining paths cost at most 24 twos,
or the cost keeps track of the exceptional strips E, the units N
replaced by fives, and the units R paid with single twos. -/
theorem spend_bounds (s : List (Bool × ℕ)) (aa b c z : ℕ)
    (hl : s.length ≤ z+4) (he : extras s ≤ 8) :
    ∃ A B C T, Spend s A B C T ∧ A ≤ aa ∧ B ≤ b ∧ C ≤ c ∧
      (T ≤ 24 ∨ ∃ E N R, T=2*E+R ∧ E ≤ 8 ∧ 3*E ≤ b+2 ∧ A=2*(aa/2) ∧
        (c ≤ 12*N+23 ∨ R ≤ z+4) ∧
        A + 2*(N+R) + 2*b + 2*E ≤ 2*units s ∧
        (A + N+R+b+E ≤ units s ∨ A + 2*(N+R)+b+E ≤ units s+z+4)) := by
  obtain ⟨r,B,E,rl,Bb,Ee,EB,stripCost,ru,rem,fill⟩ := use_fours s b
  by_cases spare : B < b
  · have small := rem spare
    exact ⟨0,B,0,2*E+units r,fill _ _ _ (just_twos r),by omega,Bb,by omega,Or.inl (by omega)⟩
  obtain ⟨A,T,pay,Ab,Tb,used,loss⟩ := use_threes r (aa/2)
  have cap := pair_capacity pay
  obtain ⟨N,R,improved,tot,cost,last⟩ := replace_pairs pay c
  refine ⟨A,B,12*N,2*E+R,fill _ _ _ improved,by omega,Bb,cost,?_⟩
  by_cases small : T = 0
  · exact Or.inl (by omega)
  exact Or.inr ⟨E,N,R,rfl,by omega,by omega,by omega,by omega,by omega,by omega⟩

end HalfBound
