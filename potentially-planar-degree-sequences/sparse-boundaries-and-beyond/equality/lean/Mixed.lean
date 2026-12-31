import HalfBound.ExactPay

namespace HalfBound.Strict

/-- Each edge of capacity at least two gets a cubic pair. There is
room to put r pairs of fives and all w fours on those edges. -/
theorem mixed {s : List Nat} {m V x w r : Nat} (len : s.length ≤ m) (vol : s.sum=V)
    (pos : 0 < x) (full : m ≤ x) (room : 2*(x+r)+w+m ≤ V+1) :
    Coins s (2*x) w (2*r) (V-2*x-w-r) := by
  let a := Coins.flags s
  have back : a.map Prod.snd = s := by simp [a, Coins.flags, Function.comp_def]
  have al : a.length=s.length := by simp [a,Coins.flags]
  have h := StripSpend.bounds a
  rw [back] at h
  have doubles : x+r ≤ StripSpend.pairs a := by omega
  have space : 2*x+w+2*r ≤ StripSpend.width a := by
    by_cases no : StripSpend.longs a = 0
    · omega
    omega
  obtain ⟨t,sp,eq⟩ := StripSpend.of_capacity doubles space (by omega)
  have paid := Coins.fromStrip sp
  rw [back] at eq paid
  rwa [show V-2*x-w-r=t by omega]

#print axioms mixed
end HalfBound.Strict
