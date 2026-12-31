import HalfBound.ExactDecode

/-! A successful depth-first scan covers every nonsymmetric candidate.
No indexing, byte widths, or ordering properties of external files are
used by the proof. -/
namespace HalfBound.StackCert
open PlanarDegreeSequences.Spectrum PlanarDegreeSequences.Extremal

private theorem fold_cover {f : ℕ → ℕ → Option ℕ} {xs : List ℕ} {i j : ℕ}
    (ok : xs.foldlM f i = some j) :
    ∀ x ∈ xs, ∃ a b, f a x = some b := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases e : f i x with
    | none => simp [e] at ok
    | some t =>
      rw [e] at ok
      intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · exact ⟨i,t,e⟩
      · exact ih ok a mem

theorem walk_sound {read : ℕ → ℕ × Code} {skip : List ℕ}
    {h rev : List ℕ} {n s cap i j : ℕ}
    (ok : walk read skip n s cap rev i = some j)
    (mem : h ∈ enumerate n s cap) (ne : rev.reverse ++ h ≠ skip) :
    ∃ c, verify (rev.reverse ++ h) c = true := by
  induction n generalizing h rev s cap i j with
  | zero =>
    rw [enumerate] at mem
    split at mem
    · rename_i hs
      have hh : h = [] := by simpa using mem
      subst h
      simp only [List.append_nil] at ne ⊢
      have hn : (rev.reverse == skip) = false := by simpa
      rw [walk]
        at ok
      simp only [hs,ite_true,hn,Bool.false_eq_true,ite_false] at ok
      cases e : read i with
      | mk t c =>
        refine ⟨c,?_⟩
        by_cases pass : verify rev.reverse c = true
        · exact pass
        · simp [e,pass] at ok
    · simp at mem
  | succ n ih =>
    rw [enumerate,List.mem_flatMap] at mem
    obtain ⟨k,hk,hs⟩ := mem
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    rw [walk] at ok
    obtain ⟨a,b,step⟩ := fold_cover ok k hk
    have ans := ih step ht
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at ans
    exact ans ne

theorem exact_of_stream {p : ℕ} {txt : String}
    (hp : 8 ≤ p) (pass : verifyStream p txt = true) : M p = (p-4)/2 := by
  have step : walk (readOne p txt.toUTF8) (symmetric p) p (6*p-12) (p-1) [] 0 =
      some txt.toUTF8.size := eq_of_beq pass
  apply exact_of_degrees hp
  intro h hh
  rw [degrees,List.mem_filter,bne_iff_ne] at hh
  exact walk_sound step hh.1 hh.2

end HalfBound.StackCert

