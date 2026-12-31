import RevisionDiskVertices

/-! Degree profile of the actual graph, obtained from the occupied
vertices and its neighbour sets. -/
namespace Recognition.RevisionDisk.Cycle
open V
variable {b : ℕ} [NeZero b]

noncomputable def degrees (hb : 5 ≤ b) (x y : Bits b) :=
  ∑ v : verts x y, ({Nat.card {u // (graph hb x y).Adj v u}} : Multiset ℕ)

theorem private_zero (s : Bool) (x y : Bits b) (a : Interior x) :
    ((listed y).map (pin (!s))).count (s,point x a) = 0 := by
  rw [Multiset.count_eq_zero,Multiset.mem_map]
  rintro ⟨v,_,e⟩
  have ev : v = point x a := congrArg Prod.snd e
  rw [ev,private_pin] at e
  cases s <;> simp at e

theorem count_left (x y : Bits b) (a : Interior x) :
    (names x y).count (false,point x a) = mesh x (incidences (point x a)) := by
  have c := Multiset.count_map_eq_count' _ (listed x) (pin_inj false) (point x a)
  rw [private_pin] at c
  erw [names_eq,Multiset.count_add,c,private_zero false x y a,add_zero,listed_count]

theorem count_right (x y : Bits b) (a : Interior y) :
    (names x y).count (true,point y a) = mesh y (incidences (point y a)) := by
  have c := Multiset.count_map_eq_count' _ (listed y) (pin_inj true) (point y a)
  rw [private_pin] at c
  erw [names_eq,Multiset.count_add,c,private_zero true y x a,zero_add,listed_count]

theorem count_rim (x y : Bits b) (i : ZMod b) :
    (names x y).count (false,ring 0 i) =
    mesh x (incidences (ring 0 i)) + mesh y (incidences (ring 0 i)) := by
  have one (s : Bool) (z : Bits b) :
      ((listed z).map (pin s)).count (false,ring 0 i) = mesh z (incidences (ring 0 i)) := by
    rw [←pin_ring s,Multiset.count_map_eq_count' _ _ (pin_inj s),listed_count]
  rw [names_eq,Multiset.count_add,one,one]

theorem interior_sum (hb : 5 ≤ b) (x : Bits b) :
    (∑ a : Interior x, ({mesh x (incidences (point x a))} : Multiset ℕ)) = inside x := by
  rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have rows : (∑ k : ↥(Finset.Icc 1 b), rowBag x k.val) =
      rowBag x 1 + (∑ k ∈ Finset.Ico 2 b, rowBag x k) + rowBag x b := by
    rw [←Finset.attach_eq_univ,Finset.sum_attach]
    have E : Finset.Icc 1 b = insert b (insert 1 (Finset.Ico 2 b)) := by ext; simp; omega
    rw [E,Finset.sum_insert (by simp;omega),Finset.sum_insert (by simp)]
    ac_rfl
  have tips' : (∑ i : ↥x, ({mesh x (incidences (tip i.val))} : Multiset ℕ)) =
      ∑ i ∈ x, ({mesh x (incidences (tip i))} : Multiset ℕ) := by
    rw [← Finset.attach_eq_univ,Finset.sum_attach x (fun i => ({mesh x (incidences (tip i))} : Multiset ℕ))]
  change ({mesh x (incidences pole)} : Multiset ℕ) + ((∑ k : ↥(Finset.Icc 1 b),rowBag x k.val) +
    (∑ i : ↥x, ({mesh x (incidences (tip i.val))} : Multiset ℕ))) = _
  rw [rows,tips',inside]
  ac_rfl

theorem degrees_eq (hb : 5 ≤ b) (x y : Bits b) :
    degrees hb x y = inside x + inside y +
      (Finset.univ : Bits b).val.map (fun i => deg x i + deg y i - 2) := by
  have expand : degrees hb x y =
      ∑ i : Index x y, ({(names x y).count (labelV x y i)} : Multiset ℕ) := by
    unfold degrees
    simp only [graph_degree]
    rw [← Finset.attach_eq_univ,Finset.sum_attach _ (fun u => ({(names x y).count u} : Multiset ℕ)),Finset.sum_eq_multiset_sum,verts_eq hb,
      Multiset.map_map,Finset.sum_eq_multiset_sum]
    rfl
  rw [expand,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have r (i : ZMod b) : (names x y).count (false,ring 0 i) = deg x i + deg y i - 2 := by
    rw [count_rim,←rim_degree hb,←rim_degree hb]
    omega
  simp only [labelV,count_left,count_right,r,interior_sum hb]
  rw [Finset.sum_eq_multiset_sum,add_comm]
  congr 1
  conv_rhs => rw [← Multiset.sum_map_singleton (Multiset.map _ _),Multiset.map_map]
  rfl

end Recognition.RevisionDisk.Cycle
