import HalfBound.ExactAlloc

/-!
# Exact allocation with a possible residual at the apex

This version of the rolling triangle counts only positive weights.
In the final cone branch a reserved unit can be removed in exchange
for one payment on each of two spokes. Each such exchange supplies
two further incidences at the apex.
-/
namespace HalfBound.Middle
open Multiset
set_option maxHeartbeats 3000000

abbrev nz (s : Slots) := (s.filter (fun e => e.2 != 0)).length
abbrev marked (s : Slots) := extras (s.filter (fun e => e.2 != 0))
def bump (k : ℕ) := if k = 0 then 0 else 1

theorem bump_le (k : ℕ) : bump k ≤ 1 := by unfold bump; split <;> omega
@[simp] theorem bump_zero : bump 0 = 0 := rfl
@[simp] theorem bump_succ (x : ℕ) : bump (x+1) = 1 := by simp [bump]
@[simp] theorem nz_cons (b : Bool) (k : ℕ) (s : Slots) :
    nz ((b,k)::s) = nz s + bump k := by
  by_cases h : k=0 <;> simp [nz,bump,h]
@[simp] theorem marked_cons (b : Bool) (k : ℕ) (s : Slots) :
    marked ((b,k)::s) = marked s + (if b then bump k else 0) := by
  cases b <;> by_cases h : k=0 <;> simp [marked,bump,h]

/-- Past the last neighbour of the largest vertex, each step adds one
new label. The next alternating residual belongs on the surviving edge.
The last two edges absorb the three reserved units. -/
private theorem tail {a b x i t s} {xs : List ℕ} (tr : Trace a b 3 i true true t s)
    (sort : (x::xs).Pairwise (· ≥ ·)) (lo : ∀ u ∈ x::xs, 6 ≤ u) :
    ∃ l, Pack (((a+1)::(b+2+alt (x::xs))::x::xs : List ℕ) + t : Multiset ℕ) l ∧
      nz l ≤ nz s+xs.length+2 ∧ marked l ≤ marked s + 2 := by
  induction xs generalizing a b x i t s with
  | nil =>
    have h := alt_eq sort (lo x (by simp))
    rw [show alt []=0 from rfl] at h
    have fin := (tr.ac 1).bc (2+alt [x])
    refine ⟨_, ⟨_,_,_,_,_,_,_,fin,?_⟩, ?_, ?_⟩
    · rw [show 3+1+(2+alt [x])=x by omega, show b+(2+alt [x])=b+2+alt [x] by omega]
      simp
    · have := bump_le (2+alt [x]); simp [Nat.add_assoc]; omega
    · have := bump_le (2+alt [x]); simp [Nat.add_assoc]; omega
  | cons y ys ih =>
    have h := alt_eq sort (lo x (by simp))
    obtain ⟨l,w,len,ex⟩ := ih (tr.strip (alt (x::y::ys))) (List.pairwise_cons.mp sort).2
      (fun u hu => lo u (by simp [hu]))
    rw [show 3+1+alt (x::y::ys)+2+alt (y::ys)=x by omega,
      show b+1+alt (x::y::ys)+1=b+2+alt (x::y::ys) by omega] at w
    have := bump_le (alt (x::y::ys))
    refine ⟨l,?_,by simp only [nz_cons,List.length_cons] at *; omega,by simpa using ex⟩
    convert w using 1
    rw [Multiset.add_cons, coe_hd, Multiset.cons_add]

/-- End the cone at the current triple and continue along the path.
When the path is empty the end payments and the reservations are merged. -/
private theorem finishTip {v a b i j t s x xs} (tr : Trace v a b false i j t s)
    (w m n : ℕ)
    (sort : (x::xs).Pairwise (· ≥ ·)) (lo : ∀ z ∈ x::xs, 6 ≤ z)
    (hz : w+m+n=alt (x::xs)) :
    ∃ l, Pack (((v+1+w)::(a+2+m)::(b+3+n)::x::xs : List ℕ) + t : Multiset ℕ) l ∧
      nz l ≤ nz s + bump w + max 2 (bump m + bump n + xs.length+1) ∧
      marked l ≤ marked s + bump w + bump m + bump n + 2 := by
  have h := alt_eq sort (lo x (by simp))
  cases xs with
  | nil =>
    have fin := ((tr.cross w).ac (m+1)).bc (n+2)
    rw [show alt []=0 from rfl] at h
    refine ⟨_, ⟨_,_,_,_,_,_,_,fin,?_⟩, ?_, ?_⟩
    · rw [show 3+w+(m+1)+(n+2)=x by omega,
        show a+1+(m+1)=a+2+m by omega,show b+1+(n+2)=b+3+n by omega]
      simp [Multiset.cons_swap]
    · simp
    · simp; omega
  | cons y ys =>
    have fin := ((tr.cross w).ac m).bc n
    obtain ⟨l,z,len,ex⟩ := tail fin.grow (List.pairwise_cons.mp sort).2
      (fun u hu => lo u (by simp [hu]))
    rw [show 3+w+m+n+1+2+alt (y::ys)=x by omega,
        show b+1+n+1+1=b+3+n by omega,show a+1+m+1=a+2+m by omega] at z
    refine ⟨l,?_, ?_, ?_⟩
    · convert z using 1
      rw [Multiset.add_cons, Multiset.add_cons,coe_hd,Multiset.cons_add,coe_hd, Multiset.cons_add, Multiset.cons_swap]
    · simp only [nz_cons,List.length_cons] at *; omega
    · simp at ex; omega


private theorem alt_parity {xs : List ℕ} (sort : xs.Pairwise (· ≥ ·)) (lo : ∀ z ∈ xs, 6 ≤ z) :
    alt xs % 2 = xs.sum % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := alt_eq sort (lo x (by simp))
    have hp := ih (List.pairwise_cons.mp sort).2 (fun z hz => lo z (by simp [hz]))
    rw [List.sum_cons]
    omega


/-- Realize the four remaining demands by the edges of K4. In the
later crossing case the last edge alone absorbs half the surplus. -/
private theorem matchFour (V X Y Z : ℕ) (flag : Bool)
    (ev : V%2 = (X+Y+Z)%2)
    (init : flag = true → X ≤ V ∧ Y ≤ V ∧ Z ≤ V)
    (later : flag = false → X+Y+Z ≤ V+2*Z ∧ Z ≤ Y) :
    ∃ u v w l m n D : ℕ,
      V = u+v+w+D ∧ X = u+l+m ∧ Y = v+l+n ∧ Z = w+m+n ∧
      D%2=0 ∧ (D>0 → V>X+Y+Z ∧ l+m+n=0) ∧ (flag=false → l=0) ∧
      (l=0 ∨ w=0) ∧ (m=0 ∨ v=0) := by
  by_cases small : V ≥ X+Y+Z
  · exact ⟨X,Y,Z,0,0,0,V-(X+Y+Z),by omega,by omega,by omega,by omega,by omega,
      by omega,by simp⟩
  let H := (X+Y+Z-V)/2
  have half : V+2*H=X+Y+Z := by dsimp [H]; omega
  cases flag with
  | false =>
    obtain ⟨_,_⟩ := later rfl
    exact ⟨X,Y-H,Z-H,0,0,H,0,by omega,by omega,by omega,by omega,by omega,
      by omega,by simp⟩
  | true =>
    obtain ⟨_,_,_⟩ := init rfl
    let l := H-Z
    let m := H-Y
    let n := H-l-m
    have lm : l+m ≤ H ∧ l+m ≤ X := by dsimp [l,m]; omega
    have ln : l+n ≤ Y := by dsimp [n,m]; omega
    have mn : m+n ≤ Z := by dsimp [n,l]; omega
    have all : l+m+n=H := by dsimp [n]; omega
    exact ⟨X-l-m,Y-l-n,Z-m-n,l,m,n,0,by omega,by omega,by omega,by omega,by omega,
      by omega,by simp; unfold l m; omega⟩

/-- The cone prefix is still open at one edge. The first edge is
exceptional. At all later positions we can insert a strip of fours. -/
private def Front (v a b : ℕ) (flag : Bool) (t : Multiset ℕ) (s : Slots) : Prop :=
  ∀ u : ℕ, Trace (v+u) (a+u) b false true true t ((flag,u)::s)

private theorem payFront {v a b flag t s} (tr : Front v a b flag t s)
    (u e l : ℕ) (hl : flag = false → l=0) (he : marked s + flag.toNat ≤ 1) :
    ∃ i j r, Trace (v+u+e) (a+u+l) (b+e+l) false i j t r ∧
      nz r ≤ nz s + bump u + bump e + bump l ∧
      marked r ≤ 1 + bump e + bump l ∧ units r=units s+u+e+l := by
  have tt := (tr u).ac e
  cases flag with
  | false =>
    have eq := hl rfl
    subst l
    refine ⟨_,_,_, tt, by simp,?_,?_⟩
    · simp at he ⊢; omega
    · simp; omega
  | true =>
    refine ⟨_,_,_, tt.bc l, by simp,?_,?_⟩
    · have := bump_le u
      simp at he ⊢; omega
    · simp; omega

private theorem advance {v a b flag t s} (tr : Front v a b flag t s)
    (X : ℕ) :
    Front (v+(X+1)+1) (b+1) 3 false ((a+X+2)::ₘt) ((flag,X+1)::s) := by
  intro d
  rw [show a+X+2=a+(X+1)+1 by omega]
  exact (tr (X+1)).swap.strip d



private theorem stopSweep {v a b flag t s} {A X Y x : ℕ} {xs : List ℕ}
    (tr : Front v a b flag t s)
    (sort : (x::xs).Pairwise (· ≥ ·)) (lo : ∀ z ∈ x::xs, 6 ≤ z)
    (len : v = units s + t.card + 2) (size : nz s ≤ t.card) (ex : marked s + flag.toNat ≤ 1)
    (cap : v+1 ≤ A)
    (ev : (A-(v+1))%2 = (X+Y+alt (x::xs))%2)
    (init : flag = true → X ≤ A-(v+1) ∧ Y ≤ A-(v+1) ∧ alt (x::xs) ≤ A-(v+1))
    (later : flag = false → X+Y+alt (x::xs) ≤ A-(v+1)+2*alt (x::xs) ∧ alt (x::xs) ≤ Y)
    (stop : A-(v+1) ≤ X+Y+alt (x::xs) ∨ xs=[] ) :
    ∃ B D l, Pack (((B::(a+2+X)::(b+3+Y)::x::xs : List ℕ) : Multiset ℕ) + t) l ∧
      A=B+D ∧ D%2=0 ∧
      (D>0 → units l + D + xs.length + t.card + 3 = A ∧
        nz l ≤ xs.length + t.card + 3 ∧ marked l ≤ 3) ∧
      nz l ≤ t.card+xs.length+5 ∧ marked l ≤ 6 := by
  obtain ⟨u,e,w,l,m,n,D,hv,hx,hy,hz,par,pos,last,lw,me⟩ :=
    matchFour _ _ _ _ _ ev init later
  by_cases gap : D>0
  · obtain ⟨big,no⟩ := pos gap
    have eqq := stop.resolve_left (by omega)
    subst xs
    let i := min 1 (D/2)
    let j := min 2 (D/2-i)
    have cut : i≤1 ∧ j≤2 ∧ 2*(i+j)≤D ∧
        (2*(i+j)<D → i=1 ∧ j=2) := by unfold j i; omega
    have he := alt_eq sort (lo x (by simp))
    rw [show alt []=0 from rfl] at he
    obtain ⟨i',j',r,f,lr,er,ur⟩ := payFront tr (u+i) (e+j) 0 (by simp) ex
    let z := w+i+j
    have fin := ((f.cross z).ac (1-i)).bc (2-j)
    have bh := bump_le (u+i)
    have be := bump_le (e+j)
    have bz := bump_le z
    have bi := bump_le (1-i)
    have bj := bump_le (2-j)
    let B := v+(u+i)+(e+j)+1+z
    have eq : A = B + (D-2*(i+j)) := by unfold B z; omega
    refine ⟨B,D-2*(i+j),_, ⟨_,_,_,_,_,_,_,fin,?_⟩,eq,by omega,?_,?_,?_⟩
    · rw [show 3+z+(1-i)+(2-j)=x by unfold z; omega,
        show a+(u+i)+0+1+(1-i)=a+2+X by omega,
        show b+(e+j)+0+1+(2-j)=b+3+Y by omega]
      simp [Multiset.cons_swap,B]
    · intro hd
      have elim := cut.2.2.2 (by omega)
      have zero1 : 1-i=0 := by omega
      have zero2 : 2-j=0 := by omega
      simp only [List.length_nil,units_cons,nz_cons,marked_cons,zero1,zero2,bump_zero,
        ↓reduceIte] at *
      unfold B at eq
      omega
    · simp only [nz_cons,bump_zero,List.length_nil] at *; omega
    · simp only [marked_cons,bump_zero,↓reduceIte] at *; omega
  obtain ⟨i,j,r,f,lr,er,ur⟩ := payFront tr u e l last ex
  obtain ⟨o,g,gl,ge⟩ := finishTip f w m n sort lo hz.symm
  rw [show a+u+l+2+m=a+2+X by omega,show b+e+l+3+n=b+3+Y by omega] at g
  have blw : bump l + bump w ≤ 1 := by
    rcases lw with h|h <;> simp [h,bump_le]
  have bme : bump m + bump e ≤ 1 := by
    rcases me with h|h <;> simp [h,bump_le]
  have be := bump_le e
  have bu := bump_le u
  have bn := bump_le n
  exact ⟨_,D,o,g,by omega,par,by omega,by omega,by omega⟩
/-- Walk the possible apex degrees instead of guessing one. The
difference V − (X+Y+Z) drops by twice the next residual plus two.
The first nonpositive value therefore fits on the newest edge. -/
private theorem sweep {v a b flag t s} {A X Y x : ℕ} {xs : List ℕ}
    (tr : Front v a b flag t s)
    (sort : (x::xs).Pairwise (· ≥ ·)) (lo : ∀ z ∈ x::xs, 6 ≤ z)
    (len : v = units s + t.card + 2) (size : nz s ≤ t.card) (ex : marked s + flag.toNat ≤ 1)
    (cap : v+1 ≤ A)
    (ev : (A-(v+1))%2 = (X+Y+alt (x::xs))%2)
    (init : flag = true → X ≤ A-(v+1) ∧ Y ≤ A-(v+1) ∧ alt (x::xs) ≤ A-(v+1))
    (later : flag = false → X+Y+alt (x::xs) ≤ A-(v+1)+2*alt (x::xs) ∧ alt (x::xs) ≤ Y) :
    ∃ B D l, Pack (((B::(a+2+X)::(b+3+Y)::x::xs : List ℕ) : Multiset ℕ) + t) l ∧
      A=B+D ∧ D%2=0 ∧
      (D>0 → units l + D + xs.length + t.card + 3 = A ∧
        nz l ≤ xs.length + t.card + 3 ∧ marked l ≤ 3) ∧
      nz l ≤ t.card+xs.length+5 ∧ marked l ≤ 6 := by
  induction xs generalizing v a b flag t s X Y x with
  | nil => exact stopSweep tr sort lo len size ex cap ev init later (.inr rfl)
  | cons y ys ih =>
    by_cases cont : X+Y+alt (x::y::ys) < A-(v+1)
    · have step := advance tr X
      have id := alt_eq sort (lo x (by simp))
      have id' := alt_eq (List.pairwise_cons.mp sort).2 (lo y (by simp))
      have he : marked ((flag,X+1)::s) + false.toNat ≤ 1 := by cases flag <;> simpa using ex
      obtain ⟨B,D,l,w,eq,par,pos,ll,ee⟩ := ih (X:=Y) (Y:=x-6) step
        (List.pairwise_cons.mp sort).2 (fun z h => lo z (by simp [h]))
        (by simp only [units_cons,card_cons]; omega) (by simp; omega) he
        (by omega) (by omega) (by simp) (by intro; omega)
      rw [show b+1+2+Y=b+3+Y by omega,show 3+3+(x-6)=x by omega] at w
      refine ⟨B,D,l,?_,eq,par,?_,?_,ee⟩
      · rw [coe_hd,coe_hd,Multiset.cons_add,Multiset.cons_add]
        rw [Multiset.add_cons,coe_hd,Multiset.cons_add,Multiset.cons_swap, show a+X+2=a+2+X by omega] at w
        exact w
      · simp only [List.length_cons,card_cons] at *; omega
      · simp only [List.length_cons,card_cons] at *; omega
    · exact stopSweep tr sort lo len size ex cap ev init later (.inl (by omega))



def Success (p : ℕ) (t : Multiset ℕ) : Prop :=
  ∃ (v D : ℕ) (r : Multiset ℕ) (s : Slots), t=(v+D)::ₘr ∧ v+D<p ∧
    D%2=0 ∧ Pack (v::ₘr) s ∧ nz s ≤ t.card + 1 ∧ marked s ≤ 6 ∧
    (D>0 → units s + D + r.card = v+D ∧ nz s ≤ r.card ∧ marked s ≤ 3) ∧
    (t.card ≤ 4 → nz s ≤ t.card)

private theorem long {A P Q x p w : ℕ} {xs : List ℕ} {t : Multiset ℕ}
    (fr : Front w w w true t []) (w2 : 2 ≤ w) (w3 : w ≤ 3)
    (sz : w=t.card+2) (hA : A < p) (pA : P ≤ A) (qA : Q ≤ A) (xA : x ≤ A)
    (hP : 5 ≤ P) (hQ : 6 ≤ Q)
    (sub : (x::xs).Pairwise (· ≥ ·)) (low : ∀ u ∈ x::xs, 6 ≤ u)
    (large : 5 ≤ xs.length + t.card + 4)
    (ev : (((A::P::Q::x::xs : List ℕ) : Multiset ℕ)+t).sum%2=0) :
    Success p (((A::P::Q::x::xs : List ℕ) : Multiset ℕ)+t) := by
  have tailpar := alt_parity sub low
  have ident := alt_eq sub (low x (by simp))
  have eq := (fr 0).balance
  have hz : units [] = 0 := rfl
  simp only [units_cons] at eq
  simp only [Multiset.sum_add,Multiset.sum_coe,List.sum_cons] at ev
  have even : (A-(w+1))%2 = (P-(w+2)+(Q-(w+3))+alt (x::xs))%2 := by
    rw [List.sum_cons] at tailpar
    omega
  obtain ⟨B,D,s,pack,ab,hd,hD,hl,he⟩ := sweep (A:=A) (X:=P-(w+2)) (Y:=Q-(w+3))
    fr sub low (by simp [hz,sz]) (by simp [nz]) (by decide) (by omega) even (by intros; omega) (by simp)
  rw [show w+2+(P-(w+2))=P by omega,show w+3+(Q-(w+3))=Q by omega] at pack
  rw [coe_hd,Multiset.cons_add] at pack
  refine ⟨B,D,_,s,?_,by omega,hd,pack,?_,he,?_,?_⟩
  · rw [← ab,coe_hd,Multiset.cons_add]
  · simp only [Multiset.card_add,Multiset.coe_card,List.length_cons]
    omega
  · intro pos
    have := hD pos
    simp only [Multiset.card_add,Multiset.coe_card,List.length_cons]
    omega
  · simp only [Multiset.card_add,Multiset.coe_card,List.length_cons]
    omega

private theorem shape {h : List ℕ} {p w g : ℕ} {t : Multiset ℕ}
    (fr : Front w w w true t []) (w2 : 2 ≤ w) (w3 : w ≤ 3)
    (sort : h.Pairwise (· ≥ ·)) (lo : ∀ u ∈ h, 6 ≤ u ∧ u < p)
    (sz : w=t.card+2) (len : 5 ≤ h.length+t.card+g) (g1 : g ≤ 1)
    (en : ((h : Multiset ℕ)+t+Multiset.replicate g 5).sum%2=0) :
    Success p ((h : Multiset ℕ)+t+Multiset.replicate g 5) := by
  match h with
  | [] | [_] | [_,_] => simp at len; omega
  | A::B::C::xs =>
    obtain ⟨h6,hA⟩ := lo A (by simp)
    obtain ⟨b6,hB⟩ := lo B (by simp)
    obtain ⟨c6,hC⟩ := lo C (by simp)
    obtain ⟨cap,rest⟩ := List.pairwise_cons.mp sort
    have ab := cap B (by simp)
    have ac := cap C (by simp)
    rcases show g=0 ∨ g=1 by omega with rfl|rfl
    · rw [Multiset.replicate_zero,add_zero] at en ⊢
      cases xs with
      | nil => simp at len; omega
      | cons x rest' =>
        exact long fr w2 w3 sz hA ab ac (cap x (by simp)) (by omega) c6
          (List.pairwise_cons.mp (List.pairwise_cons.mp rest).2).2
          (fun u hu => (lo u (by simp [hu])).1) (by simp at len; omega) en
    · have e : (((A::B::C::xs : List ℕ) : Multiset ℕ)+t+Multiset.replicate 1 5) =
          ((A::5::B::C::xs : List ℕ) : Multiset ℕ)+t := by
        rw [Multiset.replicate_succ,Multiset.replicate_zero,Multiset.add_cons,add_zero,
          coe_hd,coe_hd,coe_hd,Multiset.cons_add,Multiset.cons_add,Multiset.cons_add,
          Multiset.cons_swap]
        simp only [coe_hd,Multiset.cons_add]
      rw [e] at en ⊢
      exact long fr w2 w3 sz hA (by omega) ab ac (by decide) b6 (List.pairwise_cons.mp rest).2
        (fun u hu => (lo u (by simp [hu])).1) (by simp at len; omega) en

theorem initial {h : List ℕ} {p α γ : ℕ}
    (sort : h.Pairwise (· ≥ ·)) (lo : ∀ u ∈ h, 6 ≤ u ∧ u < p)
    (len : 5 ≤ h.length+α+γ) (a1 : α ≤ 1) (g1 : γ ≤ 1)
    (en : ((h : Multiset ℕ)+Multiset.replicate α 3+Multiset.replicate γ 5).sum%2=0) :
    Success p ((h : Multiset ℕ)+Multiset.replicate α 3+Multiset.replicate γ 5) := by
  rcases show α=0 ∨ α=1 by omega with rfl|rfl
  · have fr : Front 2 2 2 true 0 [] := fun u => Trace.start.ab u
    exact shape fr le_rfl (by decide) sort lo rfl (by simpa using len) g1 en
  · have fr : Front 3 3 3 true (3::ₘ0) [] := fun u => Trace.start.grow.ab u
    exact shape fr (by decide) le_rfl sort lo rfl (by simpa using len) g1 en

private theorem few4 {p a b c d : ℕ}
    (pa : a < p) (ba : b ≤ a) (ca : c ≤ a) (da : d ≤ a)
    (b3 : 3 ≤ b) (c3 : 3 ≤ c) (d3 : 3 ≤ d) (ev : (a+b+c+d)%2=0) :
    Success p (([a,b,c,d] : List ℕ) : Multiset ℕ) := by
  obtain ⟨u,e,w,l,m,n,D,hv,hx,hy,hz,par,pos,_,lw,me⟩ :=
    matchFour (a-3) (b-3) (c-3) (d-3) true (by omega) (by intros; omega) (by simp)
  have tr := (((((Trace.start.ab u).ac e).bc l).cross w).ac m).bc n
  rw [show 2+u+l+1+m=b by omega, show 2+e+l+1+n=c by omega,
      show 3+w+m+n=d by omega] at tr
  have blw : bump l + bump w ≤ 1 := by
    rcases lw with h|h <;> simp [h,bump_le]
  have bme : bump m + bump e ≤ 1 := by
    rcases me with h|h <;> simp [h,bump_le]
  have be := bump_le e
  have bu := bump_le u
  have bn := bump_le n
  have bw := bump_le w
  refine ⟨2+u+e+1+w,D,((([b,c,d] : List ℕ)) : Multiset ℕ),_,?_,by omega,par,
      ⟨_,_,_,_,_,_,_,tr,?_⟩,?_,?_,?_,?_⟩
  · rw [show 2+u+e+1+w+D=a by omega]; rfl
  · simp [Multiset.cons_swap]
    exact Multiset.cons_swap _ _ 0
  · simp only [nz_cons,Multiset.coe_card,List.length_cons,List.length_nil]
    have : nz [] = 0 := rfl
    omega
  · simp only [marked_cons,↓reduceIte]
    have : marked [] = 0 := rfl
    omega
  · intro hd
    have h := (pos hd).2
    have ns : nz [] = 0 := rfl
    have ms : marked [] = 0 := rfl
    have us : units [] = 0 := rfl
    simp only [nz_cons,marked_cons,↓reduceIte,units_cons,Multiset.coe_card,List.length_cons,
      List.length_nil,show l=0 by omega,show m=0 by omega,show n=0 by omega,bump_zero]
    omega
  · simp only [nz_cons,Multiset.coe_card,List.length_cons,List.length_nil]
    have : nz [] = 0 := rfl
    omega

private theorem few3 {p a b c : ℕ} (pa : a < p) (ba : b ≤ a) (ca : c ≤ a)
    (b3 : 3 ≤ b) (c3 : 3 ≤ c) (ev : (a+b+c)%2=0) :
    Success p (([a,b,c] : List ℕ) : Multiset ℕ) := by
  obtain ⟨u,e,w,l,m,n,D,hv,hx,hy,hz,par,pos,_⟩ :=
    matchFour (a-2) (b-2) (c-2) 0 true (by omega) (by intros; omega) (by simp)
  have tr := ((Trace.start.ab u).ac e).bc l
  rw [show 2+u+l=b by omega,show 2+e+l=c by omega] at tr
  have be := bump_le e
  have bu := bump_le u
  have bl := bump_le l
  have ns : nz [] = 0 := rfl
  have ms : marked [] = 0 := rfl
  have us : units [] = 0 := rfl
  refine ⟨2+u+e,D,(([b,c] : List ℕ) : Multiset ℕ),_,?_,by omega,par,
      ⟨_,_,_,_,_,_,_,tr,rfl⟩,?_,?_,?_,?_⟩
  · rw [show 2+u+e+D=a by omega]; rfl
  · simp only [nz_cons,Multiset.coe_card,List.length_cons,List.length_nil]; omega
  · simp only [marked_cons,↓reduceIte]; omega
  · intro hd
    have h := (pos hd).2
    simp only [nz_cons,marked_cons,↓reduceIte,units_cons,Multiset.coe_card,List.length_cons,
      List.length_nil,show l=0 by omega,bump_zero]
    omega
  · simp only [nz_cons,Multiset.coe_card,List.length_cons,List.length_nil]; omega

theorem few {p : ℕ} (r : List ℕ) (small : 3 ≤ r.length ∧ r.length ≤ 4)
    (lo : ∀ v ∈ r, 3 ≤ v ∧ v < p) (ev : r.sum%2=0) : Success p (r : Multiset ℕ) := by
  obtain ⟨s,e,sort⟩ := ExactAlloc.reorder r
  rw [← Multiset.coe_eq_coe.mpr e]
  have len : 3 ≤ s.length ∧ s.length ≤ 4 := by rw [e.length_eq]; exact small
  have ok : ∀ v ∈ s, 3 ≤ v ∧ v < p := fun v hv => lo v (e.mem_iff.mp hv)
  have par : s.sum%2=0 := by rw [e.sum_nat]; exact ev
  match s with
  | [a,b,c] =>
    simp [List.pairwise_cons] at sort ok par
    exact few3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | [a,b,c,d] =>
    simp [List.pairwise_cons] at sort ok par
    exact few4 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  | [] | [_] | [_,_] | _::_::_::_::_::_ => simp at len <;> omega

end HalfBound.Middle

