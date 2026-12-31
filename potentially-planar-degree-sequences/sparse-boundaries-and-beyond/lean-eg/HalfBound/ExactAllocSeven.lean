import HalfBound.ExactTrace
namespace HalfBound

/-- Three cubic face centres on K4, all incident to A.
The six slots are listed in lexicographic order. -/
def SevenPack (t : Multiset ℕ) (s : Slots) : Prop :=
  ∃ ab ac ad bc bd cd : ℕ,
    t = (([6+ab+ac+ad, 5+ab+bc+bd, 5+ac+bc+cd, 5+ad+bd+cd, 3, 3, 3] :
      List ℕ) : Multiset ℕ) ∧
    s = [(true,ab),(true,ac),(true,ad),(true,bc),(true,bd),(true,cd)]

end HalfBound

