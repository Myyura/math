import Std

/-!
# Multidegree allocations on the three small triangulations

All weights are nonnegative. On the triangular bipyramid the two
nonadjacent poles are treated as one vertex, then its incident weights
are split. No edge between those poles is ever used.
-/
namespace HalfBound

theorem k3_weights {a b c U : Nat}
    (sum : a+b+c=2*U) (ha : a ≤ U) (hb : b ≤ U) (hc : c ≤ U) :
    ∃ ab ac bc : Nat, a=ab+ac ∧ b=ab+bc ∧ c=ac+bc :=
  ⟨U-c,U-b,U-a,by omega⟩

theorem k4_weights {a b c d U : Nat}
    (sum : a+b+c+d=2*U) (ha : a ≤ U) (hb : b ≤ U) (hc : c ≤ U) (hd : d ≤ U) :
    ∃ ab ac ad bc bd cd : Nat, a=ab+ac+ad ∧ b=ab+bc+bd ∧
      c=ac+bc+cd ∧ d=ad+bd+cd := by
  let V := U-d
  let A := min a V
  let B := min b V
  let C := 2*V-A-B
  have cap : A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ A ≤ V ∧ B ≤ V ∧ C ≤ V ∧ A+B+C=2*V := by
    unfold C A B V
    omega
  obtain ⟨ab,ac,bc,ea,eb,ec⟩ := k3_weights (a:=A) (b:=B) (c:=C) (U:=V)
    (by omega) (by omega) (by omega) (by omega)
  have vu : V+d=U := by unfold V; omega
  exact ⟨ab,ac,a-A,bc,b-B,c-C,by omega⟩

theorem k5_weights {a b c d e U : Nat}
    (sum : a+b+c+d+e=2*U) (ha : a ≤ U) (hb : b ≤ U) (hc : c ≤ U)
    (hde : d+e ≤ U) :
    ∃ ab ac ad ae bc bd be cd ce : Nat,
      a=ab+ac+ad+ae ∧ b=ab+bc+bd+be ∧ c=ac+bc+cd+ce ∧
      d=ad+bd+cd ∧ e=ae+be+ce := by
  obtain ⟨ab,ac,ax,bc,bx,cx,ea,eb,ec,ex⟩ := k4_weights (by omega) ha hb hc hde
  let ad := min d ax
  let bd := min (d-ad) bx
  let cd := d-ad-bd
  have split : ad ≤ ax ∧ bd ≤ bx ∧ cd ≤ cx ∧ d=ad+bd+cd := by
    unfold cd bd ad
    omega
  exact ⟨ab,ac,ad,ax-ad,bc,bd,bx-bd,cd,cx-cd,by omega⟩

end HalfBound

