import DirectPlan
import DirectWork
import ElementaryCost

/-! Comparison costs for the direct separator order. A missing plan or
a size mismatch incurs setup and separator costs only. For a successful
match, the bound applies to the actual reindexing permutation. -/
namespace Recognition.DirectMeter
open StateIso QuotientDP ElementaryCompare ElementaryCoverage AlgorithmCost
open ElementaryCost

theorem plan_bound (H : Colored m) (n : Nat) (cap : m ≤ budget n) :
    Fits n 110000 (DirectWork.work (DirectPlan.edge H) (List.range m)) := by
  have charge := DirectWork.single_exponential (DirectPlan.edge H) (List.nodup_range (n:=m))
  rw [List.length_range] at charge
  exact widen (charge.trans (scaled 16 n m cap)) (by decide)

/-- The bag charge needs only the narrowness of the supplied order. -/
theorem bag_bound (x t : State n) (p : Equiv.Perm (Fin (orderSize t)))
    (ht : orderSize t ≤ budget n) (hx : orderSize x = orderSize t)
    (narrow : LayoutSearch.Narrow (pattern t) (width n) p) :
    Fits n 5036600 (bagWork (MinorWidth.relabel (pattern t) p) (pattern x)) :=
  ElementaryCost.bag_bound n ht (hx.trans_le ht) (LayoutSearch.layout (pattern t) p narrow)

theorem setup (n : Nat) : Fits n 10096 (localFee n) := polynomial n 10000 32

theorem plan_only (H : Colored m) (n : Nat) (cap : m ≤ budget n) :
    Fits n 5300000 (localFee n + DirectWork.work (DirectPlan.edge H) (List.range m)) :=
  widen ((setup n).plus (plan_bound H n cap)) (by decide)

theorem local_bound (H : Colored m) (x t : State n) (p : Equiv.Perm (Fin (orderSize t)))
    (cap : m ≤ budget n) (ht : orderSize t ≤ budget n) (hx : orderSize x = orderSize t)
    (narrow : LayoutSearch.Narrow (pattern t) (width n) p) :
    Fits n 5300000 (localFee n + DirectWork.work (DirectPlan.edge H) (List.range m) +
      localFee n * (bagWork (MinorWidth.relabel (pattern t) p) (pattern x) + 1)) := by
  have first := (setup n).plus (plan_bound H n cap)
  have bag := (bag_bound x t p ht hx narrow).plus (show Fits n 0 1 by simp [Fits])
  exact widen (first.plus ((setup n).prod bag)) (by decide)


/-- The comparison uses the order already saved in the catalogue.
No bag table is consulted for unequal graph orders. -/
def fee (x t : State n) (p : Equiv.Perm (Fin (orderSize t))) : Nat :=
  if orderSize x ≠ orderSize t then localFee n
  else localFee n + localFee n * (bagWork (MinorWidth.relabel (pattern t) p) (pattern x) + 1)

theorem fee_bound (x t : State n) (p : Equiv.Perm (Fin (orderSize t)))
    (ht : orderSize t ≤ budget n) (narrow : LayoutSearch.Narrow (pattern t) (width n) p) :
    Fits n 5300000 (fee x t p) := by
  unfold fee
  split
  · exact widen (setup n) (by decide)
  · rename_i eq
    have bag := (bag_bound x t p ht (not_ne_iff.mp eq) narrow).plus (show Fits n 0 1 by simp [Fits])
    exact widen ((setup n).plus ((setup n).prod bag)) (by decide)

end Recognition.DirectMeter
