import HalfBound.Sound
import HalfBound.Small
/-! The ordered high vertices. A rolling triangle presents the graph
in the order in which it can actually be built, including payments
on its edges. No geometric existence hypothesis occurs here. -/
namespace HalfBound
open Multiset
set_option maxHeartbeats 2400000

@[simp] theorem units_cons (b : Bool) (k : ℕ) (s : Slots) :
    units ((b,k)::s) = k + units s := by simp [units]
@[simp] theorem extras_cons (b : Bool) (k : ℕ) (s : Slots) :
    extras ((b,k)::s) = extras s + b.toNat := by cases b <;> simp [extras]

theorem Trace.balance {a b c i j k t s} (tr : Trace a b c i j k t s) :
    a+b+c+t.sum+12 = 6*(t.card+3) + 2*units s := by
  induction tr <;> (try simp only [sum_cons,card_cons,units_cons,sum_zero,card_zero]) <;>
    first | omega | decide

theorem Pack.balance {t : Multiset ℕ} {s : Slots} (w : Pack t s) :
    t.sum+12 = 6*t.card + 2*units s := by
  obtain ⟨_,_,_,_,_,_,_,tr,rfl⟩ := w
  have := tr.balance
  simp only [sum_cons,card_cons]
  omega

@[simp] theorem coe_hd (x : ℕ) (d : List ℕ) : ((x::d : List ℕ) : Multiset ℕ) = x::ₘ(d : Multiset ℕ) := rfl

def alt : List ℕ → ℕ
  | [] => 0
  | x::xs => x - 6 - alt xs

theorem alt_eq {x : ℕ} {xs : List ℕ} (hs : (x::xs).Pairwise (· ≥ ·)) (lo : 6 ≤ x) :
    alt (x::xs) + alt xs + 6 = x := by
  rw [alt]
  cases xs with
  | nil => simp [alt]; omega
  | cons y ys =>
    have h := (List.pairwise_cons.mp hs).1 y (by simp)
    rw [alt]
    omega

/-- Past the last neighbour of the largest vertex, each step adds one
new label. The next alternating residual belongs on the surviving edge.
The last two edges absorb the three reserved units. -/
private theorem tail {a b x i t s} {xs : List ℕ} (tr : Trace a b 3 i true true t s)
    (sort : (x::xs).Pairwise (· ≥ ·)) (lo : ∀ u ∈ x::xs, 6 ≤ u) :
    ∃ l, Pack (((a+1)::(b+2+alt (x::xs))::x::xs : List ℕ) + t : Multiset ℕ) l ∧
      l.length = s.length+xs.length+2 ∧ extras l = extras s + 2 := by
  induction xs generalizing a b x i t s with
  | nil =>
    have h := alt_eq sort (lo x (by simp))
    rw [show alt []=0 from rfl] at h
    have fin := (tr.ac 1).bc (2+alt [x])
    refine ⟨_, ⟨_,_,_,_,_,_,_,fin,?_⟩, ?_, ?_⟩
    · rw [show 3+1+(2+alt [x])=x by omega, show b+(2+alt [x])=b+2+alt [x] by omega]
      simp
    · simp [Nat.add_assoc]
    · simp [Nat.add_assoc]
  | cons y ys ih =>
    have h := alt_eq sort (lo x (by simp))
    obtain ⟨l,w,len,ex⟩ := ih (tr.strip (alt (x::y::ys))) (List.pairwise_cons.mp sort).2
      (fun u hu => lo u (by simp [hu]))
    rw [show 3+1+alt (x::y::ys)+2+alt (y::ys)=x by omega,
      show b+1+alt (x::y::ys)+1=b+2+alt (x::y::ys) by omega] at w
    refine ⟨l,?_,by simp only [List.length_cons] at *; omega,by simpa using ex⟩
    convert w using 1
    rw [Multiset.add_cons, coe_hd, Multiset.cons_add]

/-- End the cone at the current triple and continue along the path.
When the path is empty the end payments and the reservations are merged. -/
private theorem finishTip {v a b i j t s x xs} (tr : Trace v a b false i j t s)
    (w m n : ℕ)
    (sort : (x::xs).Pairwise (· ≥ ·)) (lo : ∀ z ∈ x::xs, 6 ≤ z)
    (hz : w+m+n=alt (x::xs)) :
    ∃ l, Pack (((v+1+w)::(a+2+m)::(b+3+n)::x::xs : List ℕ) + t : Multiset ℕ) l ∧
      l.length ≤ s.length + xs.length + 5 ∧ extras l ≤ extras s + 5 ∧
      (xs = [] → units l = units s+w+m+n+3) := by
  have h := alt_eq sort (lo x (by simp))
  cases xs with
  | nil =>
    have fin := ((tr.cross w).ac (m+1)).bc (n+2)
    rw [show alt []=0 from rfl] at h
    refine ⟨_, ⟨_,_,_,_,_,_,_,fin,?_⟩, ?_, ?_, ?_⟩
    · rw [show 3+w+(m+1)+(n+2)=x by omega,
        show a+1+(m+1)=a+2+m by omega,show b+1+(n+2)=b+3+n by omega]
      simp [Multiset.cons_swap]
    · simp
    · simp
    · simp; omega
  | cons y ys =>
    have fin := ((tr.cross w).ac m).bc n
    obtain ⟨l,z,len,ex⟩ := tail fin.grow (List.pairwise_cons.mp sort).2
      (fun u hu => lo u (by simp [hu]))
    rw [show 3+w+m+n+1+2+alt (y::ys)=x by omega,
        show b+1+n+1+1=b+3+n by omega,show a+1+m+1=a+2+m by omega] at z
    refine ⟨l,?_, ?_, ?_,by simp⟩
    · convert z using 1
      rw [Multiset.add_cons, Multiset.add_cons,coe_hd,Multiset.cons_add,coe_hd, Multiset.cons_add, Multiset.cons_swap]
    · simp only [List.length_cons] at *; omega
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
      D%2=0 ∧ (D>0 → V>X+Y+Z ∧ l+m+n=0) ∧ (flag=false → l=0) := by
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
      by omega,by simp⟩

/-- The cone prefix is still open at one edge. The first edge is
exceptional. At all later positions we can insert a strip of fours. -/
private def Front (v a b : ℕ) (flag : Bool) (t : Multiset ℕ) (s : Slots) : Prop :=
  ∀ u : ℕ, Trace (v+u) (a+u) b false true true t ((flag,u)::s)

private theorem payFront {v a b flag t s} (tr : Front v a b flag t s)
    (u e l : ℕ) (hl : flag = false → l=0) (he : extras s + flag.toNat ≤ 1) :
    ∃ i j r, Trace (v+u+e) (a+u+l) (b+e+l) false i j t r ∧
      r.length ≤ s.length+3 ∧ extras r ≤ 3 ∧ units r=units s+u+e+l := by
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
    · simp at he ⊢; omega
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
    (len : v = units s + s.length + 2) (ex : extras s + flag.toNat ≤ 1)
    (cap : v+1 ≤ A)
    (ev : (A-(v+1))%2 = (X+Y+alt (x::xs))%2)
    (init : flag = true → X ≤ A-(v+1) ∧ Y ≤ A-(v+1) ∧ alt (x::xs) ≤ A-(v+1))
    (later : flag = false → X+Y+alt (x::xs) ≤ A-(v+1)+2*alt (x::xs) ∧ alt (x::xs) ≤ Y)
    (stop : A-(v+1) ≤ X+Y+alt (x::xs) ∨ xs=[] ) :
    ∃ B D l, Pack (((B::(a+2+X)::(b+3+Y)::x::xs : List ℕ) : Multiset ℕ) + t) l ∧
      A=B+D ∧ D%2=0 ∧ (D>0 → units l + D + xs.length + s.length ≤ A) ∧
      l.length ≤ s.length+xs.length+8 ∧ extras l ≤ 8 := by
  obtain ⟨u,e,w,l,m,n,D,hv,hx,hy,hz,par,pos,last⟩ :=
    matchFour _ _ _ _ _ ev init later
  obtain ⟨i,j,r,f,lr,er,ur⟩ := payFront tr u e l last ex
  obtain ⟨o,g,gl,ge,gu⟩ := finishTip f w m n sort lo hz.symm
  rw [show a+u+l+2+m=a+2+X by omega,show b+e+l+3+n=b+3+Y by omega] at g
  refine ⟨_,D,o,g,by omega,par,?_,by omega,by omega⟩
  intro hd
  obtain ⟨big,no⟩ := pos hd
  have eqq := stop.resolve_left (by omega)
  have := gu eqq
  rw [eqq] at *
  simp only [List.length_nil]
  omega

/-- Walk the possible apex degrees instead of guessing one. The
difference V − (X+Y+Z) drops by twice the next residual plus two.
The first nonpositive value therefore fits on the newest edge. -/
private theorem sweep {v a b flag t s} {A X Y x : ℕ} {xs : List ℕ}
    (tr : Front v a b flag t s)
    (sort : (x::xs).Pairwise (· ≥ ·)) (lo : ∀ z ∈ x::xs, 6 ≤ z)
    (len : v = units s + s.length + 2) (ex : extras s + flag.toNat ≤ 1)
    (cap : v+1 ≤ A)
    (ev : (A-(v+1))%2 = (X+Y+alt (x::xs))%2)
    (init : flag = true → X ≤ A-(v+1) ∧ Y ≤ A-(v+1) ∧ alt (x::xs) ≤ A-(v+1))
    (later : flag = false → X+Y+alt (x::xs) ≤ A-(v+1)+2*alt (x::xs) ∧ alt (x::xs) ≤ Y) :
    ∃ B D l, Pack (((B::(a+2+X)::(b+3+Y)::x::xs : List ℕ) : Multiset ℕ) + t) l ∧
      A=B+D ∧ D%2=0 ∧ (D>0 → units l + D + xs.length + s.length ≤ A) ∧
      l.length ≤ s.length+xs.length+8 ∧ extras l ≤ 8 := by
  induction xs generalizing v a b flag t s X Y x with
  | nil => exact stopSweep tr sort lo len ex cap ev init later (.inr rfl)
  | cons y ys ih =>
    by_cases cont : X+Y+alt (x::y::ys) < A-(v+1)
    · have step := advance tr X
      have id := alt_eq sort (lo x (by simp))
      have id' := alt_eq (List.pairwise_cons.mp sort).2 (lo y (by simp))
      have he : extras ((flag,X+1)::s) + false.toNat ≤ 1 := by simpa using ex
      obtain ⟨B,D,l,w,eq,par,pos,ll,ee⟩ := ih (X:=Y) (Y:=x-6) step
        (List.pairwise_cons.mp sort).2 (fun z h => lo z (by simp [h]))
        (by simp only [units_cons,List.length_cons]; omega) he
        (by omega) (by omega) (by simp) (by intro; omega)
      rw [show b+1+2+Y=b+3+Y by omega,show 3+3+(x-6)=x by omega] at w
      refine ⟨B,D,l,?_,eq,par,?_,?_,ee⟩
      · rw [coe_hd,coe_hd,Multiset.cons_add,Multiset.cons_add]
        rw [Multiset.add_cons,coe_hd,Multiset.cons_add,Multiset.cons_swap, show a+X+2=a+2+X by omega] at w
        exact w
      · simp only [List.length_cons] at *; omega
      · simp only [List.length_cons] at *; omega
    · exact stopSweep tr sort lo len ex cap ev init later (.inl (by omega))

/-- All orders, including the one-, two- and three-vertex bases. -/
theorem allocate {h : List ℕ} (sort : h.Pairwise (· ≥ ·))
    (lo : ∀ x ∈ h, 6 ≤ x) (ev : h.sum%2=0) (nz : 1 ≤ h.length) : Alloc h := by
  by_cases tiny : h.length ≤ 3
  · exact small sort lo ev ⟨nz,tiny⟩
  match h with
  | [] | [_] | [_,_] | [_,_,_] => simp at tiny
  | A::P::Q::x::xs =>
    have hA := lo A (by simp)
    have hP := lo P (by simp)
    have hQ := lo Q (by simp)
    have cap := (List.pairwise_cons.mp sort).1
    have pA := cap P (by simp)
    have qA := cap Q (by simp)
    have xA := cap x (by simp)
    have sub := (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp sort).2).2).2
    have low : ∀ z ∈ x::xs, 6 ≤ z := fun z hz => lo z (by simp [hz])
    have par := alt_parity sub low
    have ident := alt_eq sub (low x (by simp))
    have init : Front 2 2 2 true 0 [] := fun w => Trace.start.ab w
    have even : (A-(2+1))%2 = (P-4+(Q-5)+alt (x::xs))%2 := by
      simp only [List.sum_cons] at ev par
      omega
    obtain ⟨B,D,s,pack,ab,hd,hD,hl,he⟩ := sweep (A:=A) (X:=P-4) (Y:=Q-5)
      init sub low rfl (by decide) (by omega) even (by intros; omega) (by simp)
    rw [show 2+2+(P-4)=P by omega,show 2+3+(Q-5)=Q by omega, add_zero] at pack
    refine ⟨B,D,P::Q::x::xs,s,by rw [← ab], hd, ?_, by omega, ?_, he, ?_, Or.inr (Or.inr pack), ?_⟩
    · intro pos
      have bound := hD pos
      simp only [List.length_cons,List.length_nil] at *
      omega
    · simp only [List.length_cons,List.length_nil] at *
      omega
    · have bal := pack.balance
      simp only [coe_hd,sum_cons,card_cons,coe_card,Multiset.sum_coe] at bal
      simp only [List.length_cons,List.sum_cons]
      split_ifs <;> omega
    · intro a b c t pay
      obtain ⟨_,_,_,_,_,_,_,tr,eq⟩ := pack
      rw [eq]
      exact tr.sound pay

end HalfBound
