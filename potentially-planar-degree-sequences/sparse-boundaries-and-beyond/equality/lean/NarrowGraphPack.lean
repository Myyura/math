import NarrowGraphSplit

namespace HalfBound.Strict
open Multiset SparseBoundary
set_option maxHeartbeats 158000

private theorem even_units (r s : ℕ) : r ≤ (2*r+s)/2 := by omega

private theorem weights4 {r a b c d : ℕ} (hr : 2 ≤ r) (vol : a+b+c+d = 6*r)
    (ha : a ≤ 2*r+1) (hb : b ≤ 2*r+1) (hc : c ≤ 2*r+1) (hd : d ≤ 3*r) :
    ∃ ab ac ad bc bd cd : ℕ,
      a=ab+ac+ad ∧ b=ab+bc+bd ∧ c=ac+bc+cd ∧ d=ad+bd+cd ∧
      ab+ac+ad+bc+bd+cd=3*r ∧ r ≤ ab/2+ac/2+ad/2+bc/2+bd/2+cd/2 := by
  obtain ⟨A,B,C,D,X,Y,Z,W,ea,eb,ec,ed,vol₁,A1,B1,C1,D1,vol₂,X1,Y1,Z1,W1⟩ :=
    split4 hr vol ha hb hc hd
  obtain ⟨ab,ac,ad,bc,bd,cd,h1,h2,h3,h4⟩ := k4_weights vol₁ A1 B1 C1 D1
  obtain ⟨xy,xz,xw,yz,yw,zw,m1,m2,m3,m4⟩ := k4_weights vol₂ X1 Y1 Z1 W1
  refine ⟨2*ab+xy,2*ac+xz,2*ad+xw,2*bc+yz,2*bd+yw,2*cd+zw,
      by omega,by omega,by omega,by omega,by omega,?_⟩
  have h : ab+ac+ad+bc+bd+cd=r := by omega
  rw [←h]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (even_units _ _) (even_units _ _)) (even_units _ _))
    (even_units _ _)) (even_units _ _)) (even_units _ _)

private theorem weights5 {r a b c d e : ℕ} (hr : 2 ≤ r) (vol : a+b+c+d+e = 6*r)
    (ha : a ≤ 2*r+1) (hb : b ≤ 2*r+1) (hc : c ≤ 2*r+1) (hde : d+e ≤ 3*r) :
    ∃ ab ac ad ae bc bd be cd ce : ℕ,
      a=ab+ac+ad+ae ∧ b=ab+bc+bd+be ∧ c=ac+bc+cd+ce ∧ d=ad+bd+cd ∧ e=ae+be+ce ∧
      ab+ac+ad+ae+bc+bd+be+cd+ce=3*r ∧
      r ≤ ab/2+ac/2+ad/2+ae/2+bc/2+bd/2+be/2+cd/2+ce/2 := by
  obtain ⟨A,B,C,D,E,X,Y,Z,W,U,ea,eb,ec,ed,ee,vol₁,A1,B1,C1,DE,vol₂,X1,Y1,Z1,WU⟩ :=
    split5 hr vol ha hb hc hde
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,h1,h2,h3,h4,h5⟩ := k5_weights vol₁ A1 B1 C1 DE
  obtain ⟨xy,xz,xw,xu,yz,yw,yu,zw,zu,m1,m2,m3,m4,m5⟩ := k5_weights vol₂ X1 Y1 Z1 WU
  refine ⟨2*ab+xy,2*ac+xz,2*ad+xw,2*ae+xu,2*bc+yz,2*bd+yw,2*be+yu,2*cd+zw,2*ce+zu,
      by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  have h : ab+ac+ad+ae+bc+bd+be+cd+ce=r := by omega
  rw [←h]
  repeat' first | apply Nat.add_le_add | exact even_units _ _

theorem tetra {a b c d r : ℕ} (hr : 2 ≤ r) (vol : a+b+c+d = 18+6*r)
    (a5 : 5 ≤ a) (b5 : 5 ≤ b) (c4 : 4 ≤ c) (d4 : 4 ≤ d)
    (cap : a≤2*r+6 ∧ b≤2*r+6 ∧ c≤2*r+5 ∧ d≤3*r+4) :
    Done (([a,b,c,d] : List ℕ) : Multiset ℕ) r 0 := by
  obtain ⟨ab,ac,ad,bc,bd,cd,ea,eb,ec,ed,cost,pairs⟩ :=
    weights4 (a:=a-5) (b:=b-5) (c:=c-4) (d:=d-4)
      hr (by omega) (by omega) (by omega) (by omega) (by omega)
  have fr := (((FlexTrace.start.grow.ab ad).ac bd).bc ab).cross cd
  have tr := ((fr.ac ac).bc bc).grow
  rw [show 2+1+ad+bd+1+cd=d by clear pairs; omega,show 2+1+ad+ab+1+ac+1=a by clear pairs; omega,
      show 3+bd+ab+1+bc+1=b by clear pairs; omega,show 3+cd+ac+bc+1=c by clear pairs; omega] at tr
  refine ⟨_, .inl ⟨_,_,_,_,_,_,_,tr,?_⟩,?_⟩
  · simp [Multiset.replicate_succ,Multiset.cons_swap,Multiset.add_cons]
  · apply spend
    · simp [units]; rw [←cost]; ac_rfl
    · simp [StripSpend.pairs]; apply Nat.le_trans pairs; apply le_of_eq; ac_rfl

theorem seven {a b c d r : ℕ} (hr : 2 ≤ r) (vol : a+b+c+d = 21+6*r)
    (a6 : 6 ≤ a) (b5 : 5 ≤ b) (c5 : 5 ≤ c) (d5 : 5 ≤ d)
    (cap : a≤2*r+7 ∧ b≤2*r+6 ∧ c≤2*r+6 ∧ d≤3*r+5) :
    Done (([a,b,c,d] : List ℕ) : Multiset ℕ) r 1 := by
  obtain ⟨ab,ac,ad,bc,bd,cd,ea,eb,ec,ed,cost,pairs⟩ :=
    weights4 (a:=a-6) (b:=b-5) (c:=c-5) (d:=d-5)
      hr (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_,.inr ⟨ab,ac,ad,bc,bd,cd,?_,rfl⟩,?_⟩
  · rw [show 6+ab+ac+ad=a by clear pairs; omega,show 5+ab+bc+bd=b by clear pairs; omega,
        show 5+ac+bc+cd=c by clear pairs; omega,show 5+ad+bd+cd=d by clear pairs; omega]
    simp [Multiset.replicate_succ,Multiset.cons_swap,Multiset.add_cons]
  · apply spend
    · simp [units]; rw [←cost]; ac_rfl
    · simp [StripSpend.pairs]; apply Nat.le_trans pairs; apply le_of_eq; ac_rfl

theorem bipyramid {a b c d e r : ℕ} (hr : 2 ≤ r) (vol : a+b+c+d+e = 24+6*r)
    (a6 : 6 ≤ a) (b6 : 6 ≤ b) (c4 : 4 ≤ c) (d4 : 4 ≤ d) (e4 : 4 ≤ e)
    (cap : a≤2*r+7 ∧ b≤2*r+7 ∧ c≤2*r+5 ∧ d+e≤3*r+8) :
    Done (([a,b,c,d,e] : List ℕ) : Multiset ℕ) r 0 := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,ea,eb,ec,ed,ee,cost,pairs⟩ :=
    weights5 (a:=a-6) (b:=b-6) (c:=c-4) (d:=d-4) (e:=e-4)
      hr (by omega) (by omega) (by omega) (by omega) (by omega)
  have fr := (((FlexTrace.start.grow.ab ad).ac bd).bc ab).cross cd
  have nx := (((fr.ac ac).bc bc).rotate).cross ce
  have tr := ((nx.ac ae).bc be).grow
  rw [show 2+1+ad+bd+1+cd=d by clear pairs; omega,show 2+1+ad+ab+1+ac+1+ae+1=a by clear pairs; omega,
      show 3+bd+ab+1+bc+1+be+1=b by clear pairs; omega,show 3+cd+ac+bc+1+ce=c by clear pairs; omega,
      show 3+ce+ae+be+1=e by clear pairs; omega] at tr
  refine ⟨_, .inl ⟨_,_,_,_,_,_,_,tr,?_⟩,?_⟩
  · simp [Multiset.replicate_succ,Multiset.cons_swap,Multiset.add_cons]
  · apply spend
    · simp [units]; rw [←cost]; ac_rfl
    · simp [StripSpend.pairs]; apply Nat.le_trans pairs; apply le_of_eq; ac_rfl


end HalfBound.Strict
