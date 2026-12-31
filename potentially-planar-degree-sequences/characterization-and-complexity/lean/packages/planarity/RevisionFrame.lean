import RevisionPlan

/-! Construct the skeleton, then the roots, items and starts. The first
three batches are independent of all weights. We record precisely which
vertices occur at each stage for the later connectivity argument. -/
namespace Recognition.RevisionConstruction
open Reduction RevisionBase SourceMap Plan
variable {I : Instance} {P : Plan I}

def skeleton (I : Instance) := cube (4*I.bins-1)
def opening (r : Fin I.bins) := binFace (4*r.val)

def pocket (i : Place I) : Face :=
  let v := 4*i.1.val
  if i.2 = 0 then ⟨v,v+1,root i.1⟩ else
    if i.2 = 1 then ⟨v+1,v+3,root i.1⟩ else ⟨v,v+3,root i.1⟩

def corner (i : Place I) := 4*i.1.val + (if i.2 = 0 then 0 else if i.2 = 1 then 1 else 3)
def startFace (P : Plan I) (i : Place I) : Face := ⟨corner i,root i.1,P.item i⟩
def pathFace (P : Plan I) (i : Place I) : Face := ⟨root i.1,P.item i,P.a i⟩

theorem low_open (r : Fin I.bins) (v : Nat) (h : (opening r).hit v) : v < startA I := by
  simp [opening, binFace, Face.hit] at h
  unfold startA
  omega

theorem low_corner (i : Place I) : corner i < startA I := by
  unfold corner startA
  split_ifs <;> omega

theorem open_pocket (i : Place I) (v : Nat) (h : (pocket i).hit v) :
    v < startA I ∨ v = root i.1 := by
  rcases i with ⟨r,t⟩
  fin_cases t <;> simp [pocket,Face.hit] at h ⊢ <;> unfold startA <;> omega

theorem sk_vertices (h : Valid I) (v : Nat) :
    (skeleton I).vertex v ↔ v < startA I := by
  have := h.1
  rw [skeleton,cube_vertices,startA]
  omega

structure Frame (P : Plan I) where
  roots : Mesh
  items : Mesh
  starts : Mesh
  first : Batch (skeleton I) roots (opening (I := I)) (once root) Finset.univ
  second : Batch roots items pocket (once P.item) Finset.univ
  third : Batch items starts (startFace P) (once P.a) Finset.univ

private theorem after_roots {N : Mesh} (h : Valid I)
    (b : Batch (skeleton I) N (opening (I := I)) (once root) Finset.univ) (v : Nat) :
    N.vertex v ↔ v < startA I ∨ (startR I ≤ v ∧ v < s I) := by
  rw [b.vertices, sk_vertices h, ← root_range]
  simp [once, eq_comm]

private theorem after_items {N M : Mesh} (h : Valid I)
    (b : Batch (skeleton I) N (opening (I := I)) (once root) Finset.univ)
    (d : Batch N M pocket (once P.item) Finset.univ) (v : Nat) :
    M.vertex v ↔ v < startA I ∨ (startI I ≤ v ∧ v < s I) := by
  have := positions (I := I)
  rw [d.vertices, after_roots h b]
  simp only [Finset.mem_univ,true_and,once,List.mem_singleton,eq_comm (a := v),P.item_range]
  omega

theorem frame (P : Plan I) : Nonempty (Frame P) := by
  have pos := positions (I := I)
  obtain ⟨M,b⟩ : ∃ M, Batch (skeleton I) M (opening (I := I)) (once root) Finset.univ := by
    apply single (skeleton I) (cube_stacked _) _ _ _ _ _ root_inj
    · intro r
      exact cube_bin_face _ _ (by omega)
    · intro r s e
      have := congrArg Face.a e
      simp [opening, binFace] at this
      exact Fin.ext (by omega)
    · intro r
      rw [sk_vertices P.valid]
      have := root_bounds r
      omega
  obtain ⟨N,d⟩ : ∃ N, Batch M N pocket (once P.item) Finset.univ := by
    apply single M b.stacked _ _ _ _ _ P.item_inj
    · rintro ⟨r,t⟩
      obtain ⟨a,y,z⟩ := b.fan r
      fin_cases t
      · exact a
      · exact z
      · exact y
    · rintro ⟨r,t⟩ ⟨s,u⟩ e
      have : root r = root s := by
        have := congrArg Face.c e
        simpa [pocket, apply_ite Face.c] using this
      have := root_inj this
      subst s
      fin_cases t <;> fin_cases u <;> simp [pocket] at e ⊢
    · intro i
      rw [after_roots P.valid b]
      have := P.item_bounds i
      omega
  obtain ⟨T,f⟩ : ∃ T, Batch N T (startFace P) (once P.a) Finset.univ := by
    apply single N d.stacked _ _ _ _ _ P.a_inj
    · rintro ⟨r,t⟩
      obtain ⟨_,y,z⟩ := d.fan (r,t)
      fin_cases t
      · exact y
      · exact y
      · exact z
    · exact fun _ _ e => P.item_inj (congrArg Face.c e)
    · intro i
      rw [after_items P.valid b d]
      have := P.a_bounds i
      omega
  exact ⟨M,N,T,b,d,f⟩

namespace Frame
variable (F : Frame P)

theorem roots_mem (v : Nat) :
    F.roots.vertex v ↔ v < startA I ∨ (startR I ≤ v ∧ v < s I) :=
  after_roots P.valid F.first v

theorem items_mem (v : Nat) :
    F.items.vertex v ↔ v < startA I ∨ (startI I ≤ v ∧ v < s I) :=
  after_items P.valid F.first F.second v

theorem starts_mem (v : Nat) :
    F.starts.vertex v ↔ v < startX0 I ∨ (startI I ≤ v ∧ v < s I) := by
  rw [F.third.vertices,F.items_mem]
  simp only [Finset.mem_univ,true_and,once,List.mem_singleton,eq_comm (a := v),P.a_range]
  have := positions (I := I)
  omega

theorem path_face (i : Place I) : F.starts.face (pathFace P i) := (F.third.fan i).2.2

theorem starts_adj (i : Place I) :
    F.starts.neighbors (P.a i) = [corner i,root i.1,P.item i] := by
  obtain ⟨T,hT⟩ := F.third.born i (Finset.mem_univ _)
  rw [hT _ (by simp [once])]
  simp [chain, stack, startFace]

end Frame
end Recognition.RevisionConstruction
