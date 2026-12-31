import SparseBoundary.Fan

namespace SparseBoundary.Fan

/-- Consecutive pairs use their smaller capacity internally. Each larger
member has a spare incidence and paired groups use one connecting copy.
An incoming copy, if present, goes to the larger member. -/
private theorem gap_pairs (ws : List Nat) (M i : Nat)
    (hs : ws.Pairwise (· > ·)) (hm : ∀ z ∈ ws, z ≤ M)
    (hz : ∀ z ∈ ws, 0 < z) (hi : i ≤ 1) (hin : ws = [] → i = 0) :
    ∃ ord x ds, ws.Perm ord ∧ Packing i ord x ds ∧
      ds.sum + ws.length ≤ M+1 := by
  match ws with
  | [] =>
    obtain rfl := hin rfl
    exact ⟨[],0,[],.nil,.nil,by simp⟩
  | [a] =>
    have := hm a (by simp)
    have := hz a (by simp)
    refine ⟨[a],_,_,.refl _,.cons (o:=0) (d:=a-i) (by omega) .nil,?_⟩
    simp; omega
  | c :: b :: xs =>
    have hb : 0 < b := hz b (by simp)
    have hc := hm c (by simp)
    have hbc : b < c := List.rel_of_pairwise_cons hs (by simp)
    have hm' : ∀ z ∈ xs, z ≤ b-1 := by
      intro z h
      have : z < b := List.rel_of_pairwise_cons hs.of_cons h
      omega
    let j := if xs = [] then 0 else 1-i
    obtain ⟨ord,x,ds,perm,hp,hh⟩ :=
      gap_pairs xs (b-1) j hs.of_cons.of_cons hm'
        (by intro z h; exact hz z (by simp [h]))
        (by unfold j; split <;> omega) (by intro e; simp [j,e])
    by_cases h : i=0
    · subst i
      refine ⟨b::c::ord,_,_,(List.Perm.swap b c xs).trans (perm.cons c |>.cons b),
        .cons (o:=b) (d:=0) (by omega)
          (.cons (o:=j) (d:=c-b-j) (by dsimp [j]; split <;> omega) hp),?_⟩
      simp only [List.sum_cons,List.length_cons]
      by_cases e : xs=[]
      · subst xs
        have : ds.sum = 0 := by
          obtain rfl := perm.symm.eq_nil
          have := hp.total
          simp at this; omega
        simp [j]; omega
      · simp [j,e]; omega
    · have e : j=0 := by unfold j; split <;> omega
      rw [e] at hp
      refine ⟨c::b::ord,_,_,(perm.cons b).cons c,
        .cons (o:=b) (d:=c-b-i) (by omega) (.cons (o:=0) (d:=0) (by omega) hp),?_⟩
      simp only [List.sum_cons,List.length_cons]; omega

theorem strict_layout_pairs (ws : List Nat) (M : Nat)
    (hs : ws.Pairwise (· > ·)) (hm : ∀ z ∈ ws, z ≤ M)
    (hz : ∀ z ∈ ws, 0 < z) :
    ∃ ord x ds, ws.Perm ord ∧ Packing 0 ord x ds ∧
      ds.sum + ws.length ≤ M+1 :=
  gap_pairs ws M 0 hs hm hz (by decide) (by simp)

end SparseBoundary.Fan
#print axioms SparseBoundary.Fan.strict_layout_pairs
