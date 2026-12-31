import HalfBound.Allocation
import SparseBoundary.InteriorRepairs

/-!
# A parity-sensitive allocation for the exact bound

We reserve one three and one five whenever the respective multiplicities
are odd. The three is realized by the first face of the stack, and the
five occupies the first available corner of the open triangle. This gives
an even core without modifying any prescribed degree.

The sweep below adapts the private construction of HalfBound.Allocation.
The inequality in the length invariant allows the extra initial vertex.
-/
namespace HalfBound
open Multiset SparseBoundary
set_option maxHeartbeats 3200000

namespace ExactAlloc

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
    (len : v ≥ units s + s.length + 2) (ex : extras s + flag.toNat ≤ 1)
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
    (len : v ≥ units s + s.length + 2) (ex : extras s + flag.toNat ≤ 1)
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


def highs (h : List ℕ) := h.filter (fun x => decide (6 ≤ x))

theorem decompose (h : List ℕ) (core : ∀ x ∈ h, 3 ≤ x) :
    (h : Multiset ℕ) = (highs h : Multiset ℕ) + extrasD (h.count 3) (h.count 4) (h.count 5) 0 := by
  induction h with
  | nil => simp [highs,extrasD]
  | cons x h ih =>
    have low := core x (by simp)
    have aux := ih (fun _ hx => core _ (List.mem_cons_of_mem _ hx))
    change x ::ₘ (h : Multiset ℕ) = _
    rw [aux]
    rcases show x=3 ∨ x=4 ∨ x=5 ∨ 6≤x by omega with rfl|rfl|rfl|hi
    · simp [highs,extrasD,Multiset.replicate_succ,Multiset.cons_add,Multiset.add_cons]
    · simp [highs,extrasD,Multiset.replicate_succ,Multiset.cons_add,Multiset.add_cons]
    · simp [highs,extrasD,Multiset.replicate_succ,Multiset.add_cons]
    · simp [highs,hi,show x≠3 by omega,show x≠4 by omega,show x≠5 by omega,
        Multiset.cons_add,-Multiset.cons_coe]

theorem decompose_stats (h : List ℕ) (core : ∀ x ∈ h, 3 ≤ x)
    (sum : h.sum + 12 = 6*h.length) :
    (highs h).length + h.count 3 + h.count 4 + h.count 5 = h.length ∧
    (highs h).sum + 12 = 6*(highs h).length + 3*h.count 3 + 2*h.count 4 + h.count 5 := by
  have size := congrArg Multiset.card (decompose h core)
  have total := congrArg Multiset.sum (decompose h core)
  simp [extrasD,Multiset.sum_add,Multiset.sum_replicate] at size total
  omega

theorem reorder (d : List ℕ) :
    ∃ s : List ℕ, s.Perm d ∧ s.Pairwise (· ≥ ·) := by
  let le := fun a b : ℕ => decide (a ≥ b)
  refine ⟨d.mergeSort le,List.mergeSort_perm ..,?_⟩
  simpa [le] using List.pairwise_mergeSort (le:=le) (by simp [le]; omega)
      (by simp [le]; omega) d



/-- Excess in the degree sum rules out an unpaid apex. -/
private def Enough (p : ℕ) (t : Multiset ℕ) : Prop :=
  t.sum % 2 = 0 ∧ 4*t.card+2*p+10 ≤ t.sum+12

private def Success (t : Multiset ℕ) : Prop :=
  ∃ s, Pack t s ∧ s.length ≤ t.card+4

private theorem long {A P Q x p w : ℕ} {xs : List ℕ} {t : Multiset ℕ}
    (fr : Front w w w true t []) (small : t.card ≤ 1) (w2 : 2 ≤ w) (w3 : w ≤ 3)
    (hA : A < p) (pA : P ≤ A) (qA : Q ≤ A) (xA : x ≤ A)
    (hP : 5 ≤ P) (hQ : 6 ≤ Q)
    (sub : (x::xs).Pairwise (· ≥ ·)) (low : ∀ u ∈ x::xs, 6 ≤ u)
    (en : Enough p (((A::P::Q::x::xs : List ℕ) : Multiset ℕ)+t)) :
    Success (((A::P::Q::x::xs : List ℕ) : Multiset ℕ)+t) := by
  obtain ⟨ev,vol⟩ := en
  have tailpar := alt_parity sub low
  have ident := alt_eq sub (low x (by simp))
  have eq := (fr 0).balance
  have hz : units [] = 0 := rfl
  simp only [units_cons] at eq
  simp only [Multiset.sum_add,Multiset.sum_coe,List.sum_cons,Multiset.card_add,
    Multiset.coe_card,List.length_cons] at ev vol
  have even : (A-(w+1))%2 = (P-(w+2)+(Q-(w+3))+alt (x::xs))%2 := by
    rw [List.sum_cons] at tailpar
    omega
  obtain ⟨B,D,s,pack,ab,_,hD,hl,_⟩ := sweep (A:=A) (X:=P-(w+2)) (Y:=Q-(w+3))
    fr sub low (by simp; omega) (by decide) (by omega) even (by intros; omega) (by simp)
  rw [show w+2+(P-(w+2))=P by omega,show w+3+(Q-(w+3))=Q by omega] at pack
  have bd := pack.balance
  simp only [Multiset.sum_add,Multiset.sum_coe,List.sum_cons,Multiset.card_add,
    Multiset.coe_card,List.length_cons] at bd
  have zero : D=0 := by
    by_contra hk
    have := hD (by omega)
    omega
  rw [show B=A by omega] at pack
  refine ⟨s,pack,?_⟩
  simp only [Multiset.card_add,Multiset.coe_card,List.length_cons,List.length_nil] at hl ⊢
  omega

private theorem triangle {A B C p w : ℕ} {t : Multiset ℕ}
    (fr : Front w w w true t []) (small : t.card ≤ 1) (w3 : w ≤ 3)
    (hA : A < p) (hB : B < p) (hC : C < p)
    (en : Enough p ((([A,B,C] : List ℕ) : Multiset ℕ)+t)) :
    Success ((([A,B,C] : List ℕ) : Multiset ℕ)+t) := by
  obtain ⟨ev,vol⟩ := en
  have eq := (fr 0).balance
  have hz : units [] = 0 := rfl
  simp only [units_cons] at eq
  simp only [Multiset.sum_add,Multiset.sum_coe,List.sum_cons,List.sum_nil,Multiset.card_add,
    Multiset.coe_card,List.length_cons,List.length_nil] at ev vol
  let U := (A+B+C-3*w)/2
  have heq : A+B+C=2*U+3*w := by unfold U; omega
  let i := U+w-C
  let j := U+w-B
  let k := U+w-A
  have tr := ((fr i).ac j).bc k
  rw [show w+i+j=A by unfold i j; omega,show w+i+k=B by unfold i k; omega,
      show w+j+k=C by unfold j k; omega] at tr
  refine ⟨_, ⟨_,_,_,_,_,_,_,tr,?_⟩, ?_⟩
  · simp
  · simp

private theorem shape {h : List ℕ} {p w g : ℕ} {t : Multiset ℕ}
    (fr : Front w w w true t []) (small : t.card ≤ 1) (w2 : 2 ≤ w) (w3 : w ≤ 3)
    (sort : h.Pairwise (· ≥ ·)) (lo : ∀ u ∈ h, 6 ≤ u ∧ u < p)
    (len : 3 ≤ h.length) (g1 : g ≤ 1)
    (en : Enough p ((h : Multiset ℕ)+t+Multiset.replicate g 5)) :
    Success ((h : Multiset ℕ)+t+Multiset.replicate g 5) := by
  match h with
  | [] | [_] | [_,_] => simp at len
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
      | nil => exact triangle fr small w3 hA hB hC en
      | cons x rest' =>
        exact long fr small w2 w3 hA ab ac (cap x (by simp)) (by omega) c6
          (List.pairwise_cons.mp (List.pairwise_cons.mp rest).2).2
          (fun u hu => (lo u (by simp [hu])).1) en
    · have e : (((A::B::C::xs : List ℕ) : Multiset ℕ)+t+Multiset.replicate 1 5) =
          ((A::5::B::C::xs : List ℕ) : Multiset ℕ)+t := by
        rw [Multiset.replicate_succ,Multiset.replicate_zero,Multiset.add_cons,add_zero,
          coe_hd,coe_hd,coe_hd,Multiset.cons_add,Multiset.cons_add,Multiset.cons_add,
          Multiset.cons_swap]
        simp only [coe_hd,Multiset.cons_add]
      rw [e] at en ⊢
      exact long fr small w2 w3 hA (by omega) ab ac (by decide) b6 (List.pairwise_cons.mp rest).2
        (fun u hu => (lo u (by simp [hu])).1) en

private theorem initial {h : List ℕ} {p α γ : ℕ}
    (sort : h.Pairwise (· ≥ ·)) (lo : ∀ u ∈ h, 6 ≤ u ∧ u < p)
    (len : 3 ≤ h.length) (a1 : α ≤ 1) (g1 : γ ≤ 1)
    (en : Enough p ((h : Multiset ℕ)+Multiset.replicate α 3+Multiset.replicate γ 5)) :
    Success ((h : Multiset ℕ)+Multiset.replicate α 3+Multiset.replicate γ 5) := by
  rcases show α=0 ∨ α=1 by omega with rfl|rfl
  · have fr : Front 2 2 2 true 0 [] := fun u => Trace.start.ab u
    exact shape fr (by simp) le_rfl (by decide) sort lo len g1 en
  · have fr : Front 3 3 3 true (3::ₘ0) [] := fun u => Trace.start.grow.ab u
    exact shape fr (by simp) (by decide) le_rfl sort lo len g1 en

/-- At least three high vertices are forced by the degree sum once
the number of threes is this large. -/
theorem three_high {h : List ℕ} {a b c p : ℕ}
    (hp : 223 ≤ p) (few : p-a ≤ 105) (hi : ∀ u ∈ h, 6 ≤ u ∧ u < p)
    (len : h.length+a+b+c=p) (sum : h.sum+12 = 6*h.length+3*a+2*b+c) :
    3 ≤ h.length := by
  match h with
  | [] => simp at sum len; omega
  | [u] =>
    have := (hi u (by simp)).2
    simp at sum len
    omega
  | [u,v] =>
    have hu := (hi u (by simp)).2
    have hv := (hi v (by simp)).2
    simp at sum len
    omega
  | _::_::_::_ => simp

theorem split_odd (a b c : ℕ) :
    extrasD a b c 0 =
      Multiset.replicate (a%2) 3 + Multiset.replicate (c%2) 5 +
      extrasD (2*(a/2)) b (2*(c/2)) 0 := by
  have rep (i j : ℕ) : Multiset.replicate i j =
      Multiset.replicate (i%2) j + Multiset.replicate (2*(i/2)) j := by
    rw [← Multiset.replicate_add, Nat.mod_add_div]
  unfold extrasD
  rw [rep a 3, rep c 5]
  ac_rfl

end ExactAlloc

open ExactAlloc

/-- An exact weighted triangulation, reserving one three or five for
the triangulation whenever the corresponding multiplicity is odd.
All remaining threes and fives can be used in pairs. -/
theorem exact_allocate_general {h : List ℕ} (hp : 235 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (few : h.length-h.count 3 ≤ 105) :
    ∃ (t : Multiset ℕ) (s : Slots) (x y : ℕ),
      Pack t s ∧ (h : Multiset ℕ) = t + extrasD (2*x) (h.count 4) (2*y) 0 ∧
      units s = 3*x+h.count 4+y ∧ 65 ≤ x ∧ 3 ≤ t.card ∧ t.card+h.count 4+2*y ≤ 106 ∧
      s.length ≤ t.card+4 ∧ (∀ v ∈ t, v < h.length) ∧
      t.card+h.count 4+2*y+2*x=h.length ∧
      t.card ≤ h.length - h.count 3 - h.count 4 - h.count 5 + 2 ∧
      x=h.count 3/2 ∧ y=h.count 5/2 ∧
      t=(↑(h.filter (fun u => decide (6 ≤ u))) : Multiset ℕ) +
        Multiset.replicate (h.count 3%2) 3 + Multiset.replicate (h.count 5%2) 5 := by
  have bound : ∀ u ∈ highs h, 6 ≤ u ∧ u < h.length := by
    intro u hu
    obtain ⟨mem,hi⟩ := List.mem_filter.mp hu
    exact ⟨of_decide_eq_true hi,graphic_degree_lt hg u mem⟩
  obtain ⟨len,vol⟩ := decompose_stats h core sum
  have large := three_high (by omega) few bound len vol
  obtain ⟨d,perm,sort⟩ := reorder (highs h)
  let x := h.count 3/2
  let y := h.count 5/2
  let t : Multiset ℕ := (highs h : Multiset ℕ)+
    Multiset.replicate (h.count 3%2) 3 + Multiset.replicate (h.count 5%2) 5
  have nc : t.card = (highs h).length + h.count 3%2 + h.count 5%2 := by simp [t]
  have ns : t.sum+12 = 6*t.card + 2*(3*x+h.count 4+y) := by
    rw [nc]
    simp [t,x,y,Multiset.sum_add,Multiset.sum_replicate]
    omega
  have tt : Enough h.length t := by
    unfold Enough
    unfold x y at ns
    omega
  have succeed : Success t := by
    unfold t at tt ⊢
    rw [← Multiset.coe_eq_coe.mpr perm] at tt ⊢
    exact initial sort (fun u hu => bound u (perm.mem_iff.mp hu))
      (by rw [perm.length_eq]; exact large) (by omega) (by omega) tt
  obtain ⟨s,pay,ll⟩ := succeed
  have eq := pay.balance
  have decomp : (h : Multiset ℕ) = t + extrasD (2*x) (h.count 4) (2*y) 0 := by
    rw [decompose h core,split_odd]
    unfold x y t
    ac_rfl
  have high : ∀ v ∈ t, v < h.length := by
    intro v hv
    have hm : v ∈ (h : Multiset ℕ) := by rw [decomp]; exact Multiset.mem_add.mpr (.inl hv)
    exact graphic_degree_lt hg v (Multiset.mem_coe.mp hm)
  refine ⟨t,s,x,y,pay,decomp,by omega,?_,by omega,?_,ll,high,?_,?_,rfl,rfl,rfl⟩ <;>
    (try dsimp only [x,y]) <;> omega

/-- The specialization used with the uniform stability constant. -/
theorem exact_allocate {h : List ℕ} (hp : 318 ≤ h.length)
    (core : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (few : h.length-h.count 3 ≤ 105) :
    ∃ (t : Multiset ℕ) (s : Slots) (x y : ℕ),
      Pack t s ∧ (h : Multiset ℕ) = t + extrasD (2*x) (h.count 4) (2*y) 0 ∧
      units s = 3*x+h.count 4+y ∧ 106 ≤ x ∧ 3 ≤ t.card ∧ t.card+h.count 4+2*y ≤ 106 ∧
      s.length ≤ t.card+4 ∧ (∀ v ∈ t, v < h.length) ∧
      t.card+h.count 4+2*y+2*x=h.length ∧
      t.card ≤ h.length - h.count 3 - h.count 4 - h.count 5 + 2 ∧
      x=h.count 3/2 ∧ y=h.count 5/2 ∧
      t=(↑(h.filter (fun u => decide (6 ≤ u))) : Multiset ℕ) +
        Multiset.replicate (h.count 3%2) 3 + Multiset.replicate (h.count 5%2) 5 := by
  obtain ⟨t,s,x,y,pack,decomp,weight,_,sz,rest,ll,upper,len,count,hx,hy,profile⟩ :=
    exact_allocate_general (by omega) core sum hg few
  exact ⟨t,s,x,y,pack,decomp,weight,by omega,sz,rest,ll,upper,len,count,hx,hy,profile⟩

end HalfBound

