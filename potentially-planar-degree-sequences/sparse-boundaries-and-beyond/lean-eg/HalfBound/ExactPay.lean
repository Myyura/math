import HalfBound.ExactPacking

/-! Integer allocation for the four finite tests. All coordinates after
the slot size count individual vertices in order three, four, five, two. -/
namespace HalfBound

inductive Coin : Nat → Nat → Nat → Nat → Nat → Prop
  | mixed (x b y t : Nat) (ok : b+y=0 ∨ 0<x) :
      Coin (2*x+b+2*y+t) (2*x) b (2*y) (t+y)
  | single (x t : Nat) : Coin (2*x+1+t) (2*x+2) 0 0 t
  | fours (b t : Nat) (pos : b>0) : Coin (b+1+t) 0 b 0 (2+t)
  | chain (a b j t : Nat) (del : Bool) (non : 0<a+b) :
      Coin (2*(a+b)-del.toNat+t) (2*a) (2*b) (2*j) (t+b)
  | ico {k a b c t : Nat} : Coin k a b c t → Coin (4+k) a b (10+c) t

inductive Coins : List Nat → Nat → Nat → Nat → Nat → Prop
  | nil : Coins [] 0 0 0 0
  | cons {k a b c t A B C T : Nat} {s : List Nat} :
      Coin k a b c t → Coins s A B C T → Coins (k::s) (a+A) (b+B) (c+C) (t+T)

def payPairs (V m : Nat) := (V+1-m)/2

def payRoom (V m H : Nat) :=
  let L := min m H
  min (V+1-m) (if V < 2*m then 2*L else L*(V/m)+min (V%m) L)

namespace Coins

theorem cons_at {k a b c t A B C T K X Y Z Q : Nat} {s : List Nat}
    (head : Coin k a b c t) (tail : Coins s A B C T)
    (hk : k=K) (hx : a+A=X) (hy : b+B=Y) (hz : c+C=Z) (ht : t+T=Q) :
    Coins (K::s) X Y Z Q := by
  rw [← hk,← hx,← hy,← hz,← ht]
  exact .cons head tail

theorem twice {k a b c t : Nat} {s : List Nat} (hyp : Coins (k::s) a b c t) :
    Coins ((4+k)::s) a b (10+c) t := by
  cases hyp with
  | cons head tail =>
    rw [← Nat.add_assoc]
    exact .cons (.ico head) tail

private theorem remove {s : List Nat} (large : 3*s.length < s.sum) :
    ∃ d : List Nat, d.length=s.length ∧ d.sum+4=s.sum ∧
      ∀ a b c t, Coins d a b c t → Coins s a b (10+c) t := by
  induction s with
  | nil => simp at large
  | cons k s ih =>
    simp only [List.length_cons,List.sum_cons] at large
    by_cases head : 4 ≤ k
    · refine ⟨(k-4)::s,rfl,by rw [List.sum_cons,List.sum_cons]; omega,?_⟩
      intro a b c t d
      have h := twice d
      rw [show 4+(k-4)=k by omega] at h
      exact h
    obtain ⟨d,len,vol,lift⟩ := ih (by omega)
    refine ⟨k::d,by simp [len],by rw [List.sum_cons,List.sum_cons]; omega,?_⟩
    intro a b c t ws
    cases ws with
    | cons first rest =>
      exact cons_at first (lift _ _ _ _ rest) rfl rfl rfl (by omega) rfl

end Coins

theorem pay_ico {s : List Nat} {m V q : Nat} (len : s.length ≤ m)
    (vol : s.sum=V+4*q) (room : q=0 ∨ 3*m<V+4) :
    ∃ d : List Nat, d.length ≤ m ∧ d.sum=V ∧
      ∀ a b c t, Coins d a b c t → Coins s a b (10*q+c) t := by
  induction q generalizing s with
  | zero =>
    exact ⟨s,len,by omega,fun _ _ _ _ x => by simpa using x⟩
  | succ q ih =>
    obtain ⟨r,l,rq,up⟩ := Coins.remove (s:=s) (by omega)
    obtain ⟨d,ld,vd,lift⟩ := ih (s:=r) (by omega) (by omega) (by omega)
    refine ⟨d,ld,vd,?_⟩
    intro a b c t w
    rw [show 10*(q+1)+c=10+(10*q+c) by omega]
    exact up _ _ _ _ (lift _ _ _ _ w)

theorem pay_one (s : List Nat) : Coins s 0 0 0 s.sum := by
  induction s with
  | nil => exact .nil
  | cons k s ih =>
    rw [List.sum_cons]
    exact Coins.cons_at (.mixed 0 0 0 k (.inl rfl)) ih (by omega) rfl rfl rfl (by omega)

namespace Coins

def doubles (s : List Nat) := (s.map (· / 2)).sum

theorem doubles_cons (k : Nat) (s : List Nat) :
    doubles (k::s) = k/2+doubles s := by simp [doubles]

theorem bounds (s : List Nat) :
    2*doubles s ≤ s.sum ∧ s.sum ≤ 2*doubles s+s.length := by
  induction s with
  | nil => simp [doubles]
  | cons k s ih =>
    rw [doubles_cons,List.sum_cons,List.length_cons]
    omega

/-- After all available double slots have been used, a unit still
available in an odd slot can be paid with one more cubic pair. -/
private theorem justPairs (s : List Nat) (H : Nat) (hp : H+doubles s ≤ s.sum) :
    ∃ t, Coins s (2*H) 0 0 t ∧ t+H+min H (doubles s) = s.sum := by
  induction s generalizing H with
  | nil =>
    simp [doubles] at hp
    subst H
    exact ⟨0,.nil,rfl⟩
  | cons k s ih =>
    have bound := bounds s
    rw [doubles_cons,List.sum_cons] at hp ⊢
    by_cases useOdd : k%2=1 ∧ k/2+doubles s < H
    · obtain ⟨t,pay,eq⟩ := ih (H-k/2-1) (by omega)
      refine ⟨t,?_,by omega⟩
      exact cons_at (.single (k/2) 0) pay (by omega) (by omega) rfl rfl (by omega)
    let u := min (k/2) H
    have fact : u ≤ H ∧ 2*u ≤ k ∧ (u=H ∨ u=k/2) := by unfold u; omega
    obtain ⟨t,pay,eq⟩ := ih (H-u) (by omega)
    refine ⟨(k-2*u)+t,?_,by omega⟩
    exact cons_at (.mixed u 0 0 (k-2*u) (.inl rfl)) pay
      (by omega) (by omega) rfl rfl (by omega)

end Coins

theorem pay_two {s : List Nat} {m V H : Nat} (len : s.length ≤ m)
    (vol : s.sum = V) (enough : 2*H ≤ V) :
    ∃ t, Coins s (2*H) 0 0 t ∧ t ≤ V-H-min H (payPairs V m) := by
  have cap := Coins.bounds s
  obtain ⟨t,w,e⟩ := Coins.justPairs s H (by omega)
  exact ⟨t,w,by unfold payPairs; omega⟩

namespace Coins
def longs : List Nat → Nat
  | [] => 0
  | k::s => (if 2 ≤ k then 1 else 0)+longs s

theorem long_bounds (s : List Nat) :
    longs s ≤ s.length ∧ longs s ≤ doubles s := by
  induction s with
  | nil => simp [longs,doubles]
  | cons k s ih =>
    rw [longs,List.length_cons,doubles_cons]
    split <;> omega

/-- Uncovered long edges number exactly longs-H. If fours run out,
these edges contribute at most one unit of overhead each. If fours
remain, these edges cost at most two each and short edges at most one. -/
private theorem cubicFour (s : List Nat) (H w : Nat) (pairs : H ≤ doubles s) :
    ∃ b t, Coins s (2*H) b 0 t ∧ b ≤ w ∧
      t+b+2*H ≤ s.sum+(longs s-H) ∧
      (b<w → t ≤ 2*(longs s-H)+(s.length-longs s) ∧ s.sum ≤ b+2*H+s.length) := by
  induction s generalizing H w with
  | nil =>
    simp [doubles] at pairs
    subst H
    exact ⟨0,0,.nil,by omega,by decide,by intro; decide⟩
  | cons k s ih =>
    have ⟨bl,bd⟩ := long_bounds s
    rw [doubles_cons] at pairs
    rw [longs,List.length_cons,List.sum_cons]
    by_cases short : k < 2
    · rw [ite_eq_right (Nat.not_le.mpr short)]
      obtain ⟨b,t,cs,bw,cost,left⟩ := ih H w (by omega)
      refine ⟨b,k+t,?_,bw,by omega,fun h => ?_⟩
      · exact cons_at (.mixed 0 0 0 k (.inl rfl)) cs
          (by omega) (by omega) (by omega) rfl (by omega)
      · have := left h
        omega
    rw [ite_eq_left (Nat.le_of_not_gt short)]
    by_cases zero : H=0
    · subst H
      by_cases empty : w=0
      · subst w
        exact ⟨0,(k::s).sum,pay_one _,by omega,
          by rw [List.sum_cons]; omega,by intro; omega⟩
      let v := min (k-1) w
      have lim : 1 ≤ v ∧ v+1 ≤ k ∧ v ≤ w ∧ (v=w ∨ v+1=k) := by unfold v; omega
      obtain ⟨b,t,cs,bw,cost,left⟩ := ih 0 (w-v) (by omega)
      refine ⟨v+b,2+(k-v-1)+t,?_,by omega,by omega,fun h => ?_⟩
      · exact cons_at (.fours v (k-v-1) (by omega)) cs
          (by omega) rfl rfl rfl rfl
      · have := left (by omega)
        omega
    let a := min (k/2) (max 1 (H-longs s))
    have alloc : 1 ≤ a ∧ a ≤ H ∧ 2*a ≤ k ∧ H-a ≤ doubles s ∧
        1+longs s-H = longs s-(H-a) := by unfold a; omega
    let v := min (k-2*a) w
    have lim : 2*a+v ≤ k ∧ v ≤ w ∧ (v=w ∨ 2*a+v=k) := by unfold v; omega
    obtain ⟨b,t,cs,bw,cost,left⟩ := ih (H-a) (w-v) (by omega)
    refine ⟨v+b,(k-2*a-v)+t,?_,by omega,by omega,fun h => ?_⟩
    · exact cons_at (.mixed a v 0 (k-2*a-v) (.inr (by omega))) cs
        (by omega) (by omega) rfl rfl (by omega)
    · have := left (by omega)
      omega

end Coins

theorem pay_three {s : List Nat} {m V H : Nat} (len : s.length ≤ m)
    (vol : s.sum = V) (_enough : 2*H ≤ V) (pairs : H ≤ payPairs V m) (w : Nat) :
    ∃ b t, Coins s (2*H) b 0 t ∧ b ≤ w ∧ w-b ≤ w+2*H+m-V ∧
      t ≤ max (2*(m-H)) (max (V+(m-H)-2*H-w) (m-1)) := by
  have dbl := Coins.bounds s
  have both := Coins.long_bounds s
  unfold payPairs at pairs
  obtain ⟨b,t,cs,bw,cost,left⟩ := Coins.cubicFour s H w (by omega)
  refine ⟨b,t,cs,bw,?_⟩
  by_cases full : b=w
  · omega
  have remain := left (by omega)
  by_cases long : 0 < Coins.longs s
  · omega
  · have : Coins.doubles s = 0 := by
      suffices ∀ xs : List Nat, Coins.longs xs = 0 → Coins.doubles xs = 0 from this s (by omega)
      intro xs
      induction xs with
      | nil => exact fun _ => rfl
      | cons k xs ih =>
        rw [Coins.longs,Coins.doubles_cons]
        split <;> omega
    omega

namespace Coins

theorem append {x y : List Nat} {a b c t A B C T : Nat}
    (u : Coins x a b c t) (v : Coins y A B C T) :
    Coins (x++y) (a+A) (b+B) (c+C) (t+T) := by
  induction u with
  | nil => simpa
  | cons hd tl ih =>
    rw [List.cons_append]
    exact cons_at hd ih rfl (by omega) (by omega) (by omega) (by omega)

theorem perm {x y : List Nat} {a b c t : Nat}
    (pm : x.Perm y) (w : Coins x a b c t) : Coins y a b c t := by
  induction pm generalizing a b c t with
  | nil => exact w
  | cons _ _ ih =>
    cases w with
    | cons hd tl => exact .cons hd (ih tl)
  | swap _ _ _ =>
    cases w with
    | cons hd tl =>
      cases tl with
      | cons hd' tl' =>
        exact cons_at hd' (.cons hd tl') rfl (by omega) (by omega) (by omega) (by omega)
  | trans _ _ i j => exact j (i w)

def flags (s : List Nat) := s.map (fun k => (true,k))

theorem fromStrip {a b c t : Nat} {s : List (Bool × Nat)} (w : StripSpend s a b c t) :
    Coins (s.map Prod.snd) a b c t := by
  induction w with
  | nil => exact .nil
  | cons f x y z r ok _ ih => exact .cons (.mixed x y z r (by omega)) ih

private theorem flag_bounds (s : List Nat) :
    2*StripSpend.pairs (flags s) ≤ StripSpend.width (flags s) ∧
    s.sum ≤ 2*StripSpend.pairs (flags s)+s.length ∧
    s.sum+StripSpend.longs (flags s) ≤ StripSpend.width (flags s)+s.length ∧
    StripSpend.longs (flags s) ≤ s.length ∧
    (StripSpend.longs (flags s)=0 → StripSpend.width (flags s)=0) := by
  have h := (StripSpend.bounds (flags s)).2
  simpa [flags,Function.comp_def] using h

theorem width_le (s : List Nat) : StripSpend.width (flags s) ≤ s.sum := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons k s ih =>
    change StripSpend.width ((true,k)::flags s) ≤ _
    rw [StripSpend.width,List.sum_cons]
    split <;> omega

private theorem all_long {s : List Nat} (hi : ∀ k ∈ s, 2 ≤ k) :
    2*s.length ≤ s.sum ∧ StripSpend.width (flags s)=s.sum := by
  induction s with
  | nil => exact ⟨by decide,rfl⟩
  | cons k s ih =>
    have hk := hi k (by simp)
    obtain ⟨bound,width⟩ := ih (fun c hc => hi c (List.mem_cons_of_mem _ hc))
    rw [List.length_cons,List.sum_cons]
    change _ ∧ StripSpend.width ((true,k)::flags s)=_
    rw [StripSpend.width,ite_eq_left hk,width]
    exact ⟨by omega,rfl⟩

private theorem hi_lo (s : List Nat) (d : Nat) :
    (∀ k ∈ s, k ≤ d) → s.sum ≤ s.length*d := by
  induction s with
  | nil => simp
  | cons k s ih =>
    intro cap
    have hd := cap k (by simp)
    have hs := ih (fun j hj => cap j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

private theorem lo_hi (s : List Nat) (d : Nat) :
    (∀ k ∈ s, d ≤ k) → s.length*d ≤ s.sum := by
  induction s with
  | nil => simp
  | cons k s ih =>
    intro low
    have hd := low k (by simp)
    have hs := ih (fun j hj => low j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

/-- Either the discarded terms are all at most the rounded-down
mean, or every retained term is strictly greater than that mean. -/
private theorem balanced {x y : List Nat} {V m : Nat}
    (len : x.length+y.length ≤ m) (vol : x.sum+y.sum=V)
    (ordered : ∀ a ∈ x, ∀ b ∈ y, b ≤ a) :
    x.length*(V/m)+min (V%m) x.length ≤ x.sum := by
  by_cases small : ∀ k ∈ y, k ≤ V/m
  · have hs := hi_lo y (V/m) small
    have agg := Nat.mul_le_mul_right (V/m) len
    rw [Nat.add_mul] at agg
    have dm := Nat.div_add_mod V m
    omega
  · have lo : ∀ a ∈ x, V/m+1 ≤ a := by
      intro a ha
      by_cases lt : a ≤ V/m
      · exact (small (fun b hb => Nat.le_trans (ordered a ha b hb) lt)).elim
      omega
    have high := lo_hi x (V/m+1) lo
    rw [Nat.mul_succ] at high
    omega

private theorem selected {x y : List Nat} {V m H : Nat}
    (len : x.length+y.length ≤ m) (vol : x.sum+y.sum=V)
    (size : x.length=min (min m H) (x.length+y.length))
    (ordered : ∀ a ∈ x, ∀ b ∈ y, b ≤ a)
    (_pos : 0<H) (big : m<V) :
    payRoom V m H ≤ StripSpend.width (flags x) := by
  have bx := flag_bounds x
  by_cases small : ∀ k ∈ y, k ≤ 1
  · have hs := hi_lo y 1 small
    rw [Nat.mul_one] at hs
    unfold payRoom
    dsimp only
    omega
  have lo : ∀ a ∈ x, 2 ≤ a := by
    intro a ha
    by_cases lt : a ≤ 1
    · exact (small (fun b hb => Nat.le_trans (ordered a ha b hb) lt)).elim
    omega
  have yl : 0 < y.length := by
    cases y with
    | nil => simp at small
    | cons _ _ => simp
  have eq : min m H=x.length := by omega
  have hs := balanced len vol ordered
  have all := all_long lo
  unfold payRoom
  dsimp only
  rw [eq]
  split <;> omega

end Coins

theorem pay_four {s : List Nat} {m V H w r : Nat} (len : s.length ≤ m)
    (vol : s.sum = V) (pos : 0<H) (big : m<V) (pairs : H+r ≤ payPairs V m)
    (width : 2*(H+r)+w ≤ payRoom V m H)
    (room : min m H=m ∨ H+r ≤ payPairs (payRoom V m H) (min m H)) :
    Coins s (2*H) w (2*r) (V-2*H-w-r) := by
  let le := fun a b : Nat => decide (a ≥ b)
  let d := s.mergeSort le
  have pm : d.Perm s := List.mergeSort_perm ..
  have order : d.Pairwise (· ≥ ·) := by
    simpa [d,le] using List.pairwise_mergeSort (le:=le) (by simp [le]; omega)
      (by simp [le]; omega) s
  let x := d.take (min m H)
  let y := d.drop (min m H)
  have dec : x++y = d := List.take_append_drop .. 
  have l : x.length+y.length ≤ m := by rw [← List.length_append,dec,pm.length_eq]; exact len
  have v : x.sum+y.sum = V := by rw [← List.sum_append,dec,pm.sum_nat]; exact vol
  have sz : x.length = min (min m H) (x.length+y.length) := by
    rw [← List.length_append,dec]; exact List.length_take
  rw [← dec] at order
  have sorted : ∀ a ∈ x, ∀ b ∈ y, b ≤ a := (List.pairwise_append.mp order).2.2
  have cap := Coins.selected l v sz sorted pos big
  have bound := Coins.flag_bounds x
  have wc := Coins.width_le x
  have doubles : H+r ≤ StripSpend.pairs (Coins.flags x) := by
    unfold payPairs at pairs room
    rcases room with full|enough
    · have zero : y=[] := List.length_eq_zero_iff.mp (by omega)
      rw [zero,List.sum_nil] at v
      omega
    · have premise : payRoom V m H ≤ 2*StripSpend.pairs (Coins.flags x) + min m H := by omega
      omega
  obtain ⟨t,sp,eq⟩ := StripSpend.of_capacity (b:=w) doubles (by omega) (by omega)
  have pat := Coins.fromStrip sp
  have id : (Coins.flags x).map Prod.snd = x := by simp [Coins.flags,Function.comp_def]
  rw [id] at eq pat
  have res := pat.append (pay_one y)
  rw [dec,Nat.add_zero,Nat.add_zero,Nat.add_zero,show t+y.sum=V-2*H-w-r by omega] at res
  exact res.perm pm

end HalfBound

