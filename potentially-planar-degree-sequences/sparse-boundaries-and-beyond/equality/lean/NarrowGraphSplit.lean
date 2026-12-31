import HalfBound.ExactCentre
import HalfBound.ExactAlloc
import HalfBound.ExactSmallWeights
import HalfBound.ExactWitness
import Narrow

/-!
Strict realization at every order at least ten with at most five
positions outside the cubic pairs. All noncubic targets are retained.
-/
namespace HalfBound.Strict
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Spectrum ExactAlloc
set_option maxHeartbeats 3000000

private theorem single {r d o s : ℕ} (hi : NarrowSingles r d o s) :
    ∃ D, d=2*D+s ∧ D≤r ∧ s≤r := by
  unfold NarrowSingles at hi
  exact ⟨(d-s)/2,by omega⟩

private theorem both {r d e k : ℕ} (hi : NarrowSingles r (d+e) (d%2+e%2) k) :
    ∃ W U D E, W+U=k ∧ d=2*D+W ∧ e=2*E+U ∧ D+E≤r ∧ W+U≤r := by
  unfold NarrowSingles at hi
  let W := min d (k-e%2)
  let U := k-W
  have sp : W+U=k ∧ W≤d ∧ U≤e ∧ W%2=d%2 ∧ U%2=e%2 := by
    unfold U W; omega
  exact ⟨W,U,(d-W)/2,(e-U)/2,by omega⟩

theorem split4 {r a b c d : ℕ} (hr : 2 ≤ r) (vol : a+b+c+d = 6*r)
    (ha : a ≤ 2*r+1) (hb : b ≤ 2*r+1) (hc : c ≤ 2*r+1) (hd : d ≤ 3*r) :
    ∃ A B C D X Y Z W : ℕ,
      a=2*A+X ∧ b=2*B+Y ∧ c=2*C+Z ∧ d=2*D+W ∧
      A+B+C+D=2*r ∧ A≤r ∧ B≤r ∧ C≤r ∧ D≤r ∧
      X+Y+Z+W=2*r ∧ X≤r ∧ Y≤r ∧ Z≤r ∧ W≤r := by
  obtain ⟨X,Y,Z,W,s,u,v,w,z⟩ := narrow_singles
    (o₁:=a%2) (o₂:=b%2) (o₃:=c%2) (o₄:=d%2) hr vol
    (by unfold NarrowBlock; omega) (by unfold NarrowBlock; omega)
    (by unfold NarrowBlock; omega) (by omega)
  obtain ⟨A,ea,ha',hx⟩ := single u
  obtain ⟨B,eb,hb',hy⟩ := single v
  obtain ⟨C,ec,hc',hz⟩ := single w
  obtain ⟨D,ed,hd',hw⟩ := single z
  exact ⟨A,B,C,D,X,Y,Z,W,ea,eb,ec,ed,by omega,ha',hb',hc',hd',s,hx,hy,hz,hw⟩

theorem split5 {r a b c d e : ℕ} (hr : 2 ≤ r) (vol : a+b+c+d+e = 6*r)
    (ha : a ≤ 2*r+1) (hb : b ≤ 2*r+1) (hc : c ≤ 2*r+1) (hde : d+e ≤ 3*r) :
    ∃ A B C D E X Y Z W U : ℕ,
      a=2*A+X ∧ b=2*B+Y ∧ c=2*C+Z ∧ d=2*D+W ∧ e=2*E+U ∧
      A+B+C+D+E=2*r ∧ A≤r ∧ B≤r ∧ C≤r ∧ D+E≤r ∧
      X+Y+Z+W+U=2*r ∧ X≤r ∧ Y≤r ∧ Z≤r ∧ W+U≤r := by
  obtain ⟨X,Y,Z,K,s,u,v,w,z⟩ := narrow_singles
    (o₁:=a%2) (o₂:=b%2) (o₃:=c%2) (o₄:=d%2+e%2) (d₁:=a) (d₂:=b) (d₃:=c) (d₄:=d+e) hr (by omega)
    (by unfold NarrowBlock; omega) (by unfold NarrowBlock; omega)
    (by unfold NarrowBlock; omega) (by omega)
  obtain ⟨A,ea,ha',hx⟩ := single u
  obtain ⟨B,eb,hb',hy⟩ := single v
  obtain ⟨C,ec,hc',hz⟩ := single w
  obtain ⟨W,U,D,E,su,ed,ee,hde',hwu⟩ := both z
  exact ⟨A,B,C,D,E,X,Y,Z,W,U,ea,eb,ec,ed,ee,by omega,ha',hb',hc',hde',by omega,hx,hy,hz,hwu⟩

def Done (t : Multiset ℕ) (r α : ℕ) : Prop :=
  ∃ s, (FlexPack (t + Multiset.replicate (2+α) 3) s ∨
    SevenPack (t + Multiset.replicate (2+α) 3) s) ∧ StripSpend s (2*r) 0 0 r

theorem spend {s : Slots} {r : ℕ} (vol : units s = 3*r)
    (pair : r ≤ StripSpend.pairs s) : StripSpend s (2*r) 0 0 r := by
  obtain ⟨_,width,_⟩ := StripSpend.bounds s
  obtain ⟨t,c,eq⟩ := StripSpend.of_capacity (s:=s) (x:=r) (b:=0) (y:=0)
    (by omega) (by omega) (.inr rfl)
  unfold units at vol
  rwa [show t=r by omega] at c

end HalfBound.Strict
