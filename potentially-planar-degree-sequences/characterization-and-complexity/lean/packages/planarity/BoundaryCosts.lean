import CompactBoundary

/-! A fixed-width baseline for the boundary in Section 4. The residual multiset
and global counters are separate. This prices one particular layout and says
nothing about a lower bound for other encodings or for recognition. -/
namespace Recognition.BoundaryCosts
open PlanarDegrees.Frontier PlanarDegrees.FrontierStep Recognition.CompactBoundary

/-- Two spare bits beyond ceil(log₂(n+2)) suffice for up to 3n block indices. -/
def width (n : Nat) := cost n + 2

/-- The same field works for names, degrees, both list sizes, and block indices
numbered from 1 to s with 0 reserved for a sealed edge. -/
theorem field_round_trip {n b s x : Nat} (active : b ≤ n) (sparse : s ≤ 3*b)
    (bound : x ≤ n ∨ x ≤ s) : (BitVec.ofNat (width n) x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold width
  rw [Nat.pow_add]
  have := (cost_brackets n).2
  omega

/-- Two counts b and s, name and red degree per vertex, two endpoints and
a block index per edge, plus a single open/sealed bit for each edge. -/
def rawBits (n b s : Nat) := (2 + 2*b + 3*s) * width n + s

theorem literal_width {n b s C : Nat} (order : 0 < n)
    (small : b ≤ C * ceilRoot n) (sparse : s ≤ 3*b) :
    2*b * width n ≤ rawBits n b s ∧
    rawBits n b s ≤ (2 + 14*C) * ceilRoot n * width n := by
  have root : 0 < ceilRoot n := by simp [ceilRoot, Nat.ne_of_gt order]
  constructor
  · exact (Nat.mul_le_mul_right _ (by omega : 2*b ≤ 2 + 2*b + 3*s)).trans
      (Nat.le_add_right _ _)
  calc
    rawBits n b s ≤ (2 + 2*b + 3*s + s) * width n := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by simp [width])) _
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [Nat.add_mul, Nat.mul_assoc]; omega)

/-- At an actual prefix the retained-edge bound follows from planarity. -/
theorem prefix_width {v f C : Nat} (T : PlanarDegrees.Topology.ClosedTrace v f)
    (terminal : (f+1)+4 = 2*(v+1)) (rd todo : List Face)
    (perm : (rd ++ todo).Perm (List.ofFn T.faces))
    (s : Inventory) (ok : replay (rd.flatMap Face.sides) = some s)
    (small : (activeNames s).eraseDups.length ≤ C * ceilRoot (v+1)) :
    rawBits (v+1) (activeNames s).eraseDups.length (Overlay.retained s).length ≤
      (2 + 14*C) * ceilRoot (v+1) * width (v+1) :=
  (literal_width (Nat.succ_pos _) small
    (SparseOverlay.retained_bound T terminal rd todo perm s ok)).2

end Recognition.BoundaryCosts
