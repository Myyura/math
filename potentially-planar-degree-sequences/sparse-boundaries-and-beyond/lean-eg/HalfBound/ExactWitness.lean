import HalfBound

/-! The two explicit extremal candidates. The proof uses the actual
planarity predicate and the infimum over feasible numbers of twos. -/
namespace HalfBound
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Spectrum
  PlanarDegreeSequences.Extremal

def oddSecond (p : ℕ) : List ℕ :=
  (p-1) :: (p-1) :: (p-2) :: 4 :: List.replicate (p-4) 3

/-- Reordering the prescribed list preserves its feasible set, including
when the set is empty. -/
theorem T_perm {h g : List ℕ} (e : h.Perm g) : T h = T g := by
  have eq : {t : ℕ | Budget.Feasible h 0 t} = {t : ℕ | Budget.Feasible g 0 t} := by
    ext t
    exact planaric_perm ((e.append_left (List.replicate t 2)).append_right (List.replicate 0 1))
  exact congrArg sInf eq

theorem T_of_minimum {h : List ℕ} {t : ℕ} (m : Budget.IsMinimum h 0 t) : T h = t := by
  have avail : Set.Nonempty {s : ℕ | Budget.Feasible h 0 s} := ⟨t,m.1⟩
  apply Nat.le_antisymm
  · exact Nat.sInf_le (s:={s : ℕ | Budget.Feasible h 0 s}) m.1
  · exact m.2 _ (Nat.sInf_mem avail)

theorem T_symmetric {p : ℕ} (hp : 8 ≤ p) : T (symmetric p) = (p-4)/2 :=
  T_of_minimum (symmetric_minimum p hp).2

theorem oddSecond_distinct {p : ℕ} (hp : 8 ≤ p) :
    ¬ (oddSecond p).Perm (symmetric p) := by
  intro perm
  have h : 4 ∈ symmetric p := perm.mem_iff.mp (by simp [oddSecond])
  simp only [symmetric,List.mem_cons,List.mem_replicate] at h
  omega

theorem oddSecond_core {p : ℕ} (hp : 8 ≤ p) (odd : p%2=1) :
    oddSecond p = core 1 ((p-4)/2) := by
  let m := (p-4)/2
  change oddSecond p = core 1 m
  have h1 : 1+2*m+3=p-1 := by unfold m; omega
  have h2 : 2*m+3=p-2 := by unfold m; omega
  have h3 : 2*m+1=p-4 := by unfold m; omega
  simp [core,oddSecond,h1,h2,h3]

theorem oddSecond_witness {p : ℕ} (hp : 8 ≤ p) (odd : p%2=1) :
    let h := oddSecond p
    h.length = p ∧ (∀ x ∈ h, 3 ≤ x) ∧ h.sum + 12 = 6*p ∧
    Graphic h ∧ Budget.IsMinimum h 0 ((p-4)/2) ∧
    ∀ t : ℕ, Planaric (h ++ List.replicate t 2) ↔ (p-4)/2 ≤ t := by
  let m := (p-4)/2
  have k : p-(2*m+4)=1 := by unfold m; omega
  have eq : core (p-(2*m+4)) m = oddSecond p := by
    rw [k]
    exact (oddSecond_core hp odd).symm
  have ok : (oddSecond p).length = p ∧ (∀ x ∈ oddSecond p, 3 ≤ x) ∧
      (oddSecond p).sum + 12 = 6*p ∧ Graphic (oddSecond p) ∧
      Budget.IsMinimum (oddSecond p) 0 m := by
    rw [← eq]
    exact fixed_order_spectrum (p:=p) (m:=m) (by omega) le_rfl
  obtain ⟨len,lo,total,gr,mi⟩ := ok
  refine ⟨len,lo,total,gr,mi,?_⟩
  intro t
  rw [append_iff (h:=oddSecond p) (by omega) lo (by omega) gr, T_of_minimum mi]

theorem T_oddSecond {p : ℕ} (hp : 8 ≤ p) (odd : p%2=1) :
    T (oddSecond p) = (p-4)/2 :=
  T_of_minimum (oddSecond_witness hp odd).2.2.2.2.1

end HalfBound

