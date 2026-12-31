import HalfBound.ExactWitness
import HalfBound.ExactStripReplay

/-!
# Exhaustive verification at fixed order

Nonincreasing lists are generated recursively. Each first entry lies
between the ceiling of the remaining average and the largest possible
entry after reserving three units for each later entry. Only the symmetric
family is excluded, since it already has a uniform theorem. Coverage is
proved by membership, independently of file ordering, ranks or counts.
-/
namespace HalfBound.StackCert
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Spectrum
  PlanarDegreeSequences.Extremal

def enumerate : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, s, _ => if s=0 then [[]] else []
  | n+1, s, cap =>
      let hi := min cap (s-3*n)
      let lo := max 3 ((s+n)/(n+1))
      (List.range (hi+1-lo)).flatMap fun i =>
        let d := hi-i
        (enumerate n (s-d) d).map (d :: ·)

private theorem sum_bounds (d : List ℕ) (cap : ℕ) (lo : ∀ x ∈ d, 3 ≤ x)
    (hi : ∀ x ∈ d, x ≤ cap) :
    3*d.length ≤ d.sum ∧ d.sum ≤ cap*d.length := by
  induction d with
  | nil => simp
  | cons x d ih =>
    have h := ih (fun _ hx => lo _ (List.mem_cons_of_mem _ hx))
      (fun _ hx => hi _ (List.mem_cons_of_mem _ hx))
    have := lo x (by simp)
    have := hi x (by simp)
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

theorem mem_enumerate {h : List ℕ} {n s cap : ℕ} :
    h ∈ enumerate n s cap ↔ h.length = n ∧ h.sum = s ∧
      (∀ x ∈ h, 3 ≤ x) ∧ (∀ x ∈ h, x ≤ cap) ∧ h.Pairwise (· ≥ ·) := by
  induction n generalizing h s cap with
  | zero =>
    cases h <;> simp [enumerate,eq_comm]
  | succ n ih =>
    let hi := min cap (s-3*n)
    let lo := max 3 ((s+n)/(n+1))
    rw [enumerate,List.mem_flatMap]
    constructor
    · rintro ⟨i,ix,hs⟩
      have lt : i < hi+1-lo := List.mem_range.mp ix
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hs
      obtain ⟨len,sum,dl,du,sort⟩ := ih.mp hd
      have ub : hi-i ≤ cap ∧ 3*n+(hi-i) ≤ s ∧ 3 ≤ hi-i := by
        unfold hi lo at *
        omega
      change ((hi-i) :: d).length = _ ∧ _
      change d.sum = s-(hi-i) at sum
      simp only [List.length_cons,List.sum_cons,List.forall_mem_cons,List.pairwise_cons]
      exact ⟨by omega,by omega,⟨ub.2.2,dl⟩,⟨ub.1,
        fun x hx => Nat.le_trans (du x hx) ub.1⟩,du,sort⟩
    · rintro ⟨len,sum,hl,hu,order⟩
      cases h with
      | nil => simp at len
      | cons d tail =>
        have dl := hl d (by simp)
        have du := hu d (by simp)
        have low : ∀ x ∈ tail, 3 ≤ x := fun _ hx => hl _ (List.mem_cons_of_mem _ hx)
        obtain ⟨high,sort⟩ := List.pairwise_cons.mp order
        have ⟨lb,ub⟩ := sum_bounds tail d low high
        simp only [List.length_cons,List.sum_cons] at len sum
        have nlen : tail.length = n := by omega
        rw [nlen] at lb ub
        have avg : (s+n)/(n+1) ≤ d := by
          rw [Nat.div_le_iff_le_mul (by omega),Nat.mul_succ]
          omega
        have rng : d ≤ hi ∧ lo ≤ d := by unfold hi lo; omega
        refine ⟨hi-d,List.mem_range.mpr (show hi-d < hi+1-lo by omega),?_⟩
        apply List.mem_map.mpr
        change ∃ t ∈ enumerate n (s-(hi-(hi-d))) (hi-(hi-d)), (hi-(hi-d))::t = d::tail
        rw [show hi-(hi-d)=d by omega]
        exact ⟨tail,ih.mpr ⟨nlen,by omega,low,high,sort⟩,rfl⟩

def degrees (p : ℕ) : List (List ℕ) :=
  (enumerate p (6*p-12) (p-1)).filter (· != symmetric p)

theorem mem_degrees {h : List ℕ} {p : ℕ} (hp : 8 ≤ p) :
    h ∈ degrees p ↔ h.length = p ∧ h.sum + 12 = 6*p ∧
      (∀ x ∈ h, 3 ≤ x) ∧ (∀ x ∈ h, x < p) ∧
      h.Pairwise (· ≥ ·) ∧ h ≠ symmetric p := by
  rw [degrees,List.mem_filter,mem_enumerate,bne_iff_ne]
  constructor
  · rintro ⟨⟨l,s,lo,hi,order⟩,ne⟩
    exact ⟨l,by omega,lo,fun x hx => by have := hi x hx; omega,order,ne⟩
  · rintro ⟨l,s,lo,hi,order,ne⟩
    exact ⟨⟨l,by omega,lo,fun x hx => by have := hi x hx; omega,order⟩,ne⟩

def verifyZip : List (List ℕ) → List Code → Bool
  | [], [] => true
  | h::hs, c::cs => verify h c && verifyZip hs cs
  | _, _ => false

def verifyAll (p : ℕ) (certs : List Code) : Bool :=
  verifyZip (degrees p) certs

def block (p start : ℕ) (certs : List Code) : Bool :=
  verifyZip (((degrees p).drop start).take certs.length) certs

private theorem zip_sound {ds : List (List ℕ)} {cs : List Code}
    (pass : verifyZip ds cs = true) : ∀ h ∈ ds, ∃ c, verify h c = true := by
  induction ds generalizing cs with
  | nil => simp
  | cons d ds ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [verifyZip,Bool.and_eq_true] at pass
      intro h mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact ⟨c,pass.1⟩
      · exact ih pass.2 h tail

theorem exact_of_degrees {p : ℕ} (hp : 8 ≤ p)
    (pass : ∀ h ∈ degrees p, ∃ c, verify h c = true) : M p = (p-4)/2 := by
  obtain ⟨greatest,low,_⟩ := maximum_and_bounds hp
  obtain ⟨h,len,core,sum,hg,mi⟩ := greatest.1
  let le := fun a b : ℕ => decide (a ≥ b)
  let d := h.mergeSort le
  have perm : d.Perm h := List.mergeSort_perm ..
  have order : d.Pairwise (· ≥ ·) := by
    simpa [d,le] using List.pairwise_mergeSort (le:=le) (by simp [le]; omega)
      (by simp [le]; omega) h
  have eq : T d = M p := (T_perm perm).trans (T_of_minimum mi)
  by_cases special : d = symmetric p
  · rw [← eq,special,T_symmetric hp]
  have dlen := perm.length_eq.trans len
  have dsum : d.sum + 12 = 6*p := by rw [perm.sum_nat,sum]
  have dlo : ∀ x ∈ d, 3 ≤ x := fun _ hx => core _ (perm.mem_iff.mp hx)
  have dhi : ∀ x ∈ d, x < p := by
    intro x hx
    rw [← len]
    exact graphic_degree_lt hg x (perm.mem_iff.mp hx)
  obtain ⟨c,ok⟩ := pass d ((mem_degrees hp).mpr ⟨dlen,dsum,dlo,dhi,order,special⟩)
  obtain ⟨t,budget,plane⟩ := sound ok
  have dg := (graphic_perm perm).mpr hg
  have small := (append_iff (h:=d) (by omega) dlo (by omega) dg t).mp plane
  omega

theorem exact_of_verifyAll {p : ℕ} {certs : List Code} (hp : 8 ≤ p)
    (pass : verifyAll p certs = true) : M p = (p-4)/2 :=
  exact_of_degrees hp (zip_sound pass)

/-- Half-open block interval. The proof of coverage never assumes
that the file generator counted or sorted anything correctly. -/
def Covers (p start finish : ℕ) : Prop :=
  ∀ i, start ≤ i → i < finish → ∀ h, (degrees p)[i]? = some h → ∃ c, verify h c = true

theorem covers_of_block {p start finish : ℕ} {certs : List Code}
    (pass : block p start certs = true) (count : start+certs.length = finish) :
    Covers p start finish := by
  intro i lo hi h at_i
  apply zip_sound pass h
  apply List.mem_iff_getElem?.mpr
  refine ⟨i-start,?_⟩
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_sub_of_le lo]
  exact at_i

theorem Covers.append {p i j k : ℕ} (a : Covers p i j) (b : Covers p j k) :
    Covers p i k := by
  intro n lo hi
  by_cases lt : n < j
  · exact a n lo lt
  · exact b n (by omega) hi

theorem exact_of_covers {p finish : ℕ} (hp : 8 ≤ p) (pass : Covers p 0 finish)
    (total : (degrees p).length ≤ finish) : M p = (p-4)/2 := by
  apply exact_of_degrees hp
  intro h mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  exact pass i (Nat.zero_le _) (by omega) _ (List.getElem?_eq_getElem lt)

end HalfBound.StackCert
