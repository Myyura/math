import RevisionDiskGraph

/-!
All identifications of two cycle boundaries. A reflection shifts the
numbering by one more position at each successive depth. In particular
one cannot just reflect the outer cycle while fixing the other labels.
-/
namespace Recognition.RevisionDisk.Cycle
open V
variable {b : ℕ} [NeZero b]

def consecutive (i j : ZMod b) := j=i+1 ∨ j+1=i

theorem all_turns (hb : 5 ≤ b) (f : Equiv.Perm (ZMod b))
    (ok : ∀ i, consecutive (f i) (f (i+1))) : ∃ t, ∀ i, f i = vertex t i := by
  have start : ∃ t, f 0 = vertex t 0 ∧ f 1 = vertex t 1 := by
    rcases ok 0 with h|h
    · exact ⟨(false,f 0),by simp [vertex],by simpa [vertex] using h⟩
    · exact ⟨(true,f 1),by simpa [vertex] using h.symm,by simp [vertex]⟩
  obtain ⟨t,a,c⟩ := start
  have next (i : ZMod b) : f (i+1+1) = f (i+1) + f (i+1) - f i := by
    have ne := f.injective.ne (plus_two hb i)
    rcases ok i with e|e <;> rcases ok (i+1) with g|g
    · rw [g,e]; abel
    · exact (ne (add_right_cancel (g.trans e))).elim
    · exact (ne (g.trans e)).elim
    · rw [←g,←e,←g]; abel
  have step (i : ZMod b) : vertex t (i+1+1) = vertex t (i+1) + vertex t (i+1) - vertex t i := by
    unfold vertex; split <;> abel
  have ev (n : ℕ) : f ↑n = vertex t ↑n ∧ f (↑n+1) = vertex t (↑n+1) := by
    induction n with
    | zero => simpa using And.intro a c
    | succ n ih => rw [Nat.cast_succ,next,step,ih.1,ih.2]; exact ⟨rfl,rfl⟩
  exact ⟨t,fun i => by simpa using (ev i.val).1⟩

def undo (t : Turn b) : Turn b := (t.1,if t.1 then t.2 else -t.2)
def depth (t : Turn b) (k : ℕ) (i : ZMod b) :=
  if t.1 then t.2+1-k-i else t.2+i
def rename (t : Turn b) : V b → V b
  | pole => pole
  | tip i => tip (edge t i)
  | ring k i => ring k (depth t k i)

omit [NeZero b] in
@[simp] theorem rename_undo (t : Turn b) (u : V b) : rename (undo t) (rename t u) = u := by
  rcases t with ⟨s,z⟩
  cases u <;> cases s <;> simp [rename,depth,edge,undo]

theorem act_undo (t : Turn b) (x : Bits b) : act (act x t) (undo t) = x := by
  ext i
  rcases t with ⟨s,z⟩
  cases s <;> simp [undo,edge]

theorem act_card (t : Turn b) (x : Bits b) : (act x t).card = x.card := by
  apply Finset.card_bij' (fun i _ => edge t i) (fun j _ => edge (undo t) j)
  · exact fun _ hi => (mem_act _ _ _).mp hi
  all_goals rcases t with ⟨s,z⟩; cases s <;> simp [edge,undo]

def adjacent (x : Bits b) (u v : V b) := (u,v) ∈ darts x ∨ (v,u) ∈ darts x

theorem touching (x : Bits b) (u v : V b) :
    adjacent x u v ↔
    (∃ i, arc i = (u,v) ∨ arc i = (v,u)) ∨
    (∃ a : Edge x, ends x a = (u,v) ∨ ends x a = (v,u)) := by
  simp only [adjacent,dart_formula,rimD,innerD,rev,Multiset.mem_map,Multiset.mem_add,
    Finset.mem_val,Finset.mem_univ,true_and]
  constructor
  · rintro ((⟨i,e⟩|⟨a,e⟩|⟨z,⟨a,rfl⟩,e⟩)|(⟨i,e⟩|⟨a,e⟩|⟨z,⟨a,rfl⟩,e⟩))
    · exact .inl ⟨i,.inl e⟩
    · exact .inr ⟨a,.inl e⟩
    · exact .inr ⟨a,.inr (congrArg Prod.swap e)⟩
    · exact .inl ⟨i,.inr e⟩
    · exact .inr ⟨a,.inr e⟩
    · exact .inr ⟨a,.inl (congrArg Prod.swap e)⟩
  · rintro (⟨i,e|e⟩|⟨a,e|e⟩)
    · exact .inl (.inl ⟨i,e⟩)
    · exact .inr (.inl ⟨i,e⟩)
    · exact .inl (.inr (.inl ⟨a,e⟩))
    · exact .inr (.inr (.inl ⟨a,e⟩))

theorem moved (t : Turn b) (x : Bits b) {u v} (m : adjacent (act x t) u v) :
    adjacent x (rename t u) (rename t v) := by
  have boundary (i : ZMod b) :
      adjacent x (rename t (arc i).1) (rename t (arc i).2) := by
    refine (touching ..).mpr (.inl ⟨edge t i,?_⟩)
    rcases t with ⟨s,z⟩
    cases s
    · left; simp [arc,edge,depth,rename,add_assoc]
    · right; simp [arc,edge,depth,rename]; abel
  have interior (a : Edge (act x t)) :
      adjacent x (rename t (ends _ a).1) (rename t (ends _ a).2) := by
    apply (touching ..).mpr
    right
    rcases a with i|⟨k,i,j⟩|⟨i,j⟩
    · exact ⟨.inl (depth t b i),.inl rfl⟩
    · rcases t with ⟨s,z⟩
      cases s
      · refine ⟨.inr (.inl (k,z+i,j)),.inl ?_⟩
        fin_cases j <;> simp [ends,rename,depth,add_assoc]
      · fin_cases j
        · refine ⟨.inr (.inl (k,depth (true,z) (k.val+1) (i+1),0)),.inr ?_⟩
          simp [ends,rename,depth]; abel
        · refine ⟨.inr (.inl (k,depth (true,z) (k.val+1) i,2)),.inl ?_⟩
          simp [ends,rename,depth]; abel
        · refine ⟨.inr (.inl (k,depth (true,z) (k.val+1) i,1)),.inl ?_⟩
          simp [ends,rename,depth]; abel
    · let r : ↥x := ⟨edge t i.val,(mem_act ..).mp i.property⟩
      rcases t with ⟨s,z⟩
      cases s
      · refine ⟨.inr (.inr (r,j)),.inl ?_⟩
        fin_cases j <;> simp [ends,rename,r,depth,edge,add_assoc]
      · fin_cases j
        · refine ⟨.inr (.inr (r,1)),.inl ?_⟩
          simp [ends,rename,r,depth,edge]; abel
        · refine ⟨.inr (.inr (r,0)),.inl ?_⟩
          simp [ends,rename,r,depth,edge]
        · refine ⟨.inr (.inr (r,2)),.inl ?_⟩
          simp [ends,rename,r,depth,edge]
  rcases (touching ..).mp m with ⟨i,e|e⟩|⟨a,e|e⟩
  · simpa [e] using boundary i
  · simpa [e,adjacent] using (boundary i).symm
  · simpa [e,adjacent] using interior a
  · simpa [e,adjacent] using (interior a).symm

theorem moved_iff (t : Turn b) (x : Bits b) (u v) :
    adjacent (act x t) u v ↔ adjacent x (rename t u) (rename t v) := by
  refine ⟨moved t x,fun h => ?_⟩
  have m := moved (undo t) (act x t) (u:=rename t u) (v:=rename t v)
  rw [act_undo,rename_undo,rename_undo] at m
  exact m h

def inImage (x : Bits b) (f : V b → U b) (z w : U b) :=
  ∃ a c, adjacent x a c ∧ f a = z ∧ f c = w

theorem edge_decomposition (x y : Bits b) (z w : U b) :
    (z,w) ∈ ledger x y ↔ inImage x (pin false) z w ∨ inImage y (pin true) z w := by
  have eq : ledger x y = (darts x).map (pair (pin false)) +
      rev ((darts y).map (pair (pin true))) := by
    rw [ledger,sphere,Multiset.add_bind,front,back]
  constructor
  · rw [eq]
    simp only [Multiset.mem_add,rev,Multiset.mem_map]
    rintro (⟨⟨a,c⟩,h,rfl'⟩|⟨_,⟨⟨a,c⟩,h,rfl⟩,eq'⟩)
    · exact .inl ⟨a,c,.inl h,Prod.mk.inj rfl'⟩
    · exact .inr ⟨c,a,.inr h,Prod.mk.inj eq'⟩
  · have left {a c : V b} (h : (a,c) ∈ darts x) :
        (pin false a,pin false c) ∈ ledger x y := by
      rw [eq]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨_,h,rfl⟩))
    have right {a c : V b} (h : (a,c) ∈ darts y) :
        (pin true c,pin true a) ∈ ledger x y := by
      rw [eq]
      exact Multiset.mem_add.mpr (.inr
        (Multiset.mem_map.mpr ⟨_,Multiset.mem_map.mpr ⟨_,h,rfl⟩,rfl⟩))
    rintro (⟨a,c,h|h,rfl,rfl⟩|⟨a,c,h|h,rfl,rfl⟩)
    · exact left h
    · exact sphere_twin x y (left h)
    · exact sphere_twin x y (right h)
    · exact right h

theorem aligned_edges (hb : 5 ≤ b) (x y : Bits b) (t : Turn b)
    (z w : verts x (act y t)) :
    (graph hb x (act y t)).Adj z w ↔
      inImage x (pin false) z.val w.val ∨
      inImage y (pin true ∘ rename (undo t)) z.val w.val := by
  rw [show (graph hb x (act y t)).Adj z w ↔ _ from edge_decomposition x (act y t) z.val w.val]
  apply or_congr_right
  constructor
  · rintro ⟨a,c,h,r,s⟩
    exact ⟨_,_,moved t y h,by simpa using r,by simpa using s⟩
  · rintro ⟨a,c,h,r,s⟩
    have e := moved (undo t) (act y t) (u:=a) (v:=c)
    rw [act_undo] at e
    exact ⟨_,_,e h,r,s⟩

theorem seam_labels (t : Turn b) (i : ZMod b) :
    pin true (rename (undo t) (ring 0 (vertex t i))) = pin false (ring 0 i) := by
  have e : ring 0 (vertex t i) = rename t (ring 0 i) := by simp [rename,depth,vertex]
  rw [e,rename_undo,pin_ring,pin_ring]

omit [NeZero b] in
theorem turn_auto (t : Turn b) :
    Function.Bijective (vertex t) ∧ ∀ i, consecutive (vertex t i) (vertex t (i+1)) := by
  rcases t with ⟨s,z⟩
  cases s
  · refine ⟨⟨fun _ _ e => add_left_cancel e,fun i => ⟨i-z,by simp [vertex]⟩⟩,?_⟩
    intro i
    left
    simp [vertex,add_assoc]
  · refine ⟨⟨fun _ _ e => by simpa [vertex] using e,fun i => ⟨z+1-i,by simp [vertex]⟩⟩,?_⟩
    intro i
    right
    simp [vertex]
    abel

theorem seam_iff (t : Turn b) (u v : V b) :
    pin false u = pin true (rename (undo t) v) ↔
      ∃ i, u = ring 0 i ∧ v = ring 0 (vertex t i) := by
  constructor
  · intro eq
    have h : u = rename (undo t) v := congrArg Prod.snd eq
    have ex : ∃ i, u = ring 0 i := by
      by_contra h'
      rw [← h] at eq
      simp [pin,h'] at eq
    obtain ⟨i,rfl⟩ := ex
    refine ⟨i,rfl,?_⟩
    have inj : Function.Injective (rename (undo t)) :=
      Function.LeftInverse.injective (rename_undo (undo t))
    apply inj
    apply pin_inj true
    rw [←h,seam_labels,pin_ring,pin_ring]
  · rintro ⟨i,rfl,rfl⟩
    exact (seam_labels t i).symm

end Recognition.RevisionDisk.Cycle
