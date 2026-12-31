import HalfBound.Allocation
import HalfBound.Faces

/-! A static view of Lemma 4.2. This statement retains the marked
edges and the final faces. The budget argument also has a direct proof
via the rolling triangle and verified graph operations. -/
namespace HalfBound

theorem Layout.faces {u : Multiset ℕ} {s : Slots} (h : Layout u s) : FaceCert u s := by
  rcases h with ⟨rfl,rfl⟩ | ⟨w,rfl,rfl⟩ | ⟨_,_,_,_,_,_,_,tr,rfl⟩
  · exact FaceCert.one
  · exact FaceCert.two w
  · exact tr.faces

/-- Number of edges when the high-vertex list has length z. -/
def mu (z : ℕ) : ℕ := if 3 ≤ z then 3*z-6 else z*(z-1)/2

/-- The residual D belongs to the first entry A, which was chosen
largest. The bound on slots counts even slots of weight zero. -/
theorem allocation_faces (A : ℕ) (r : List ℕ) (sort : (A::r).Pairwise (· ≥ ·))
    (lo : ∀ x ∈ A::r, 6 ≤ x) (even : (A+r.sum)%2=0) :
    ∃ (D : ℕ) (s : Slots),
      D ≤ A ∧ D%2 = 0 ∧
      FaceCert (↑((A-D)::r) : Multiset ℕ) s ∧
      2*mu (r.length+1) + 2*units s + D = A + r.sum ∧
      s.length ≤ (r.length+1)+4 ∧ extras s ≤ 8 ∧
      (D>0 → units s+D+r.length ≤ A+3) ∧
      (D>0 → r.length+1 ≤ 3 → units s+D+r.length = A) := by
  obtain ⟨v,D,t,s,e,par,cap,tight,len,ex,bal,layout,_⟩ :=
    allocate sort lo (by simpa only [List.sum_cons] using even) (by simp)
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  refine ⟨D,s,by omega,par,?_,?_,len,ex,cap,tight⟩
  · rw [Nat.add_sub_cancel]
    exact layout.faces
  · simp only [List.length_cons,List.sum_cons] at bal
    unfold mu
    by_cases large : 3 ≤ r.length+1
    · simp only [large, ↓reduceIte]
      split_ifs at bal <;> omega
    · have small : r.length = 0 ∨ r.length = 1 := by omega
      rcases small with eq|eq <;> simp [eq] at bal ⊢ <;> omega

end HalfBound
