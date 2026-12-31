import HalfBound.Delay
import HalfBound.Patch
import HalfBound.LowWedge

/-! Deferred additions are realized in reverse order.  The ambient graph
may have grown since an edge was marked.  Its extra vertices are kept in
a complement and are not counted twice.  Each endpoint receives its copies of the
five-regular block only after the last edge operation. -/

namespace HalfBound
open SparseBoundary SparseBoundary.Graph

namespace Realize
variable {n N : ℕ} {G : Graph n} {K : Graph N}
variable {d : Fin n → ℕ} {a : Fin n → Fin n → Prop} {m : Multiset ℕ}

private def Real (t : Multiset ℕ) := ∀ l : List ℕ, (l : Multiset ℕ) = t → Planaric l

private theorem real_of {l : List ℕ} (h : Planaric l) (e : (l : Multiset ℕ) = m) :
    Real m := by
  intro d hd
  exact (planaric_perm (Multiset.coe_eq_coe.mp (hd.trans e.symm))).mpr h

private theorem lift_degree {z : ℕ} {x : Multiset ℕ} (D : Fin n → ℕ)
    (i : Fin n) (hd : Real (Finset.univ.val.map D + m)) (hc : Real (z ::ₘ x)) :
    Real (Finset.univ.val.map (fun j => D j + (if j=i then z else 0)) + m + x) := by
  let S := (Finset.univ : Finset (Fin n)).val.erase i
  have part : Finset.univ.val = i ::ₘ S := (Multiset.cons_erase (by simp)).symm
  have noti : i ∉ S :=
    (Multiset.nodup_cons.mp (part ▸ Finset.univ.nodup : (i ::ₘ S).Nodup)).1
  have fst : Planaric (D i :: (S.map D + m).toList) := by
    apply hd
    rw [part,Multiset.map_cons,Multiset.cons_add]
    change D i ::ₘ (↑(S.map D + m).toList : Multiset ℕ) = _
    rw [Multiset.coe_toList]
  have snd : Planaric (z :: x.toList) := by
    apply hc
    change z ::ₘ (↑x.toList : Multiset ℕ) = _
    rw [Multiset.coe_toList]
  apply real_of (wedge fst snd)
  rw [part,Multiset.map_cons]
  have keep : S.map (fun j => D j + (if j=i then z else 0)) = S.map D := by
    apply Multiset.map_congr rfl
    intro j hj
    simp [show j ≠ i from fun h => noti (h ▸ hj)]
  change (D i + z) ::ₘ (↑((S.map D + m).toList ++ x.toList) : Multiset ℕ) = _
  rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList,keep,
      Multiset.cons_add,Multiset.cons_add,ite_eq_left rfl]

private def Seed (k : ℕ) := Multiset.replicate (6*k) 5
private def Local (q : Pay) (flag : Bool) :=
  Multiset.replicate q.threes 3 + Multiset.replicate (if flag then q.four else 0) 4 +
  Multiset.replicate (q.two + 2*q.extra flag) 2
private def Seeds :=
  ∀ k : ℕ, k % 2 = 0 → Planaric (k :: List.replicate (6*k) 5)

private theorem at_ends (seeds : Seeds) {u v : Fin n} (ne : u ≠ v)
    (q : Pay) (ok : q.valid) (flag : Bool) (D : Fin n → ℕ)
    (hd : Real (Finset.univ.val.map D + m + Local q flag)) :
    Real (Finset.univ.val.map (fun j => D j + (if j=u ∨ j=v then q.cone else 0))
      + m + q.rest flag) := by
  have seed : Real (q.cone ::ₘ Seed q.cone) := by
    apply real_of (seeds q.cone ok)
    change q.cone ::ₘ (↑(List.replicate (6*q.cone) 5 : List ℕ) : Multiset ℕ) = _
    rw [Multiset.coe_replicate]
    rfl
  have e : q.rest flag = Local q flag + Seed q.cone + Seed q.cone := by
    unfold Pay.rest extrasD Local Seed Pay.fives Pay.twos
    rw [show 12*q.cone = 6*q.cone + 6*q.cone by omega, Multiset.replicate_add]
    ac_rfl
  rw [add_assoc] at hd
  have h1 := lift_degree _ u hd seed
  rw [add_assoc] at h1
  have h2 := lift_degree _ v h1 seed
  have changeD : (fun j => D j + (if j=u then q.cone else 0) + (if j=v then q.cone else 0)) =
      (fun j => D j + (if j=u ∨ j=v then q.cone else 0)) := by
    funext j
    by_cases e : j=u <;> by_cases f : j=v <;> simp [e,f] <;> grind
  rw [changeD] at h2
  rw [e]
  simpa only [add_assoc] using h2

private theorem residual {f : Fin n → Fin N} (inj : Function.Injective f) :
    ∃ X : Multiset (Fin N), Finset.univ.val = Finset.univ.val.map f + X := by
  apply exists_add_of_le
  apply (Multiset.le_iff_subset (Multiset.Nodup.map inj Finset.univ.nodup)).mpr
  intro x _
  simp

private theorem fresh_of {f : Fin n → Fin N} {X : Multiset (Fin N)}
    (cover : Finset.univ.val = Finset.univ.val.map f + X) (y) (hy : y ∈ X) (i : Fin n) :
    y ≠ f i := by
  rintro rfl
  have nd : (Finset.univ.val.map f + X).Nodup := cover ▸ Finset.univ.nodup
  apply Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2 _ hy
  exact Multiset.mem_map_of_mem f (by simp)

private theorem dominates (r : Reserve G d a m) : ∀ i, G.degree i ≤ d i := by
  induction r with
  | start => exact fun _ => le_rfl
  | add _ _ ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_rfl
    · simp only [Fin.cases_succ,degree_adjoin_succ]
      exact Nat.add_le_add_right (ih j) _
  | pay _ _ _ _ _ _ ih => exact fun j => le_trans (ih j) (Nat.le_add_right ..)

private theorem cover_after {f : Fin n → Fin N} {X : Multiset (Fin N)}
    (cover : Finset.univ.val = Finset.univ.val.map f + X)
    {u v : Fin n} {h : ℕ} {D : Multiset ℕ}
    (p : Patch K (f u) (f v) h D) :
    ∃ Y : Multiset (Fin p.n'),
      Finset.univ.val = Finset.univ.val.map (p.f ∘ f) + Y ∧
      Y.map p.H.degree = X.map K.degree + D := by
  obtain ⟨Z, hz⟩ := residual p.inj
  have z : Z.map p.H.degree = D := by
    have eq := p.extra
    rw [hz, Multiset.map_add,Multiset.map_map] at eq
    exact add_left_cancel eq
  refine ⟨X.map p.f + Z, ?_, ?_⟩
  · rw [hz,cover,Multiset.map_add,Multiset.map_map,add_assoc]
  · rw [Multiset.map_add, Multiset.map_map,z]
    congr 1
    apply Multiset.map_congr rfl
    intro y hy
    simp [p.deg,fresh_of cover y hy]

private def Meets (G : Graph n) (d : Fin n → ℕ)
    (a : Fin n → Fin n → Prop) (m : Multiset ℕ) :=
  ∀ {N : ℕ} (K : Graph N) (_ : K.Planar) (f : Fin n → Fin N) (_ : Function.Injective f)
    (_ : ∀ i j, G.adj i j = true → ¬ a i j → K.adj (f i) (f j) = true)
    (X : Multiset (Fin N)) (_ : Finset.univ.val = Finset.univ.val.map f + X),
    Real (Finset.univ.val.map (fun i => K.degree (f i) + (d i - G.degree i)) +
       X.map K.degree + m)

private theorem startOK : Meets G G.degree (fun _ _ => True) 0 := by
  intro N K hp f _ _ X cover
  apply real_of (planaric_profile hp)
  simp only [Nat.sub_self,add_zero]
  have all : (↑(List.ofFn K.degree) : Multiset ℕ) = Finset.univ.val.map K.degree := by simp
  rw [all,cover,Multiset.map_add, Multiset.map_map]
  rfl

private theorem addOK (row : Fin n → Bool) (ih : Meets G d a m) :
    Meets (adjoinRow row G)
      (Fin.cases ((adjoinRow row G).degree 0) (fun x => d x + (row x).toNat)) (fresh a) m := by
  intro N K hp f inj keep X cover
  have cover' : Finset.univ.val = Finset.univ.val.map (f ∘ Fin.succ) + (f 0 ::ₘ X) := by
    rw [cover, Fin.univ_succ]
    simp [Function.comp_def]
    exact Multiset.cons_add _ (↑(List.ofFn (fun x : Fin n => f x.succ)) : Multiset (Fin N)) X
  have keep' : ∀ i j, G.adj i j=true → ¬ a i j → K.adj (f i.succ) (f j.succ)=true := by
    intro i j h na
    exact keep i.succ j.succ (by simpa [incident] using h) na
  have h := ih K hp _ (inj.comp (Fin.succ_injective _)) keep' _ cover'
  rw [map_succ]
  simp only [Function.comp_def,Fin.cases_zero, Fin.cases_succ, degree_adjoin_succ,
    Nat.add_sub_add_right,Nat.sub_self,Nat.add_zero,Multiset.map_cons,Multiset.add_cons,
    Multiset.cons_add] at h ⊢
  exact h

private theorem rsymm (r : Reserve G d a m) : ∀ i j, a i j → a j i := by
  induction r with
  | start => exact fun _ _ => id
  | add _ _ ih =>
    intro i j
    refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
    · exact id
    · exact id
    · exact id
    · exact ih x y
  | pay _ _ _ _ _ _ ih =>
    intro i j h
    exact ⟨ih i j h.1,by have := h.2; grind⟩

private theorem payOK (seeds : Seeds) (r : Reserve G d a m) {u v : Fin n}
    (edge : G.adj u v = true) (openEdge : a u v) (q : Pay) (ok : q.valid) (flag : Bool)
    (ih : Meets G d a m) :
    Meets G (fun x => d x + (if x=u ∨ x=v then q.gain flag else 0))
      (spare a u v) (m + q.rest flag) := by
  intro N K hp f inj keep X cover
  have ne : u ≠ v := by rintro rfl; simp at edge
  have e := keep u v edge (fun h => h.2 (.inl ⟨rfl,rfl⟩))
  obtain ⟨p⟩ : Nonempty (Patch K (f u) (f v) (q.gain flag - q.cone) (Local q flag)) :=
    patch hp e q flag
  obtain ⟨Y, cover', more⟩ := cover_after cover p
  have keep' : ∀ i j, G.adj i j=true → ¬ a i j →
      p.H.adj ((p.f ∘ f) i) ((p.f ∘ f) j)=true := by
    intro i j h na
    apply p.keep _ _ (keep i j h (fun hs => na hs.1))
    simp only [inj.eq_iff]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact na openEdge
    · exact na (rsymm r _ _ openEdge)
  have recd := ih p.H p.plane _ (p.inj.comp inj) keep' _ cover'
  rw [more] at recd
  let D := fun i => p.H.degree ((p.f ∘ f) i) + (d i - G.degree i)
  have pay : Real (Finset.univ.val.map D + (X.map K.degree + m) + Local q flag) := by
    change Real (Finset.univ.val.map D + (X.map K.degree + Local q flag) + m) at recd
    convert recd using 1
    ac_rfl
  have h := at_ends seeds ne q ok flag D pay
  have gain : q.cone ≤ q.gain flag := by
    unfold Pay.gain Pay.units
    split <;> omega
  have fin : (fun i => D i + (if i=u ∨ i=v then q.cone else 0)) =
      (fun i => K.degree (f i) +
        (d i + (if i=u ∨ i=v then q.gain flag else 0) - G.degree i)) := by
    funext i
    simp only [D,Function.comp_apply,p.deg,inj.eq_iff]
    have := dominates r i
    split <;> omega
  rw [fin] at h
  simpa only [add_assoc] using h

private theorem meets (seeds : Seeds) (r : Reserve G d a m) : Meets G d a m := by
  induction r with
  | start => exact startOK
  | add _ row ih => exact addOK row ih
  | pay r edge op q ok flag ih => exact payOK seeds r edge op q ok flag ih

end Realize
open Realize

theorem Delivers.planar {m : Multiset ℕ} (w : Delivers m)
    (cone : ∀ k : ℕ, k % 2 = 0 → Planaric (k :: List.replicate (6*k) 5))
    (d : List ℕ) (eq : (d : Multiset ℕ) = m) : Planaric d := by
  obtain ⟨n,D,e⟩ := w
  have h := meets cone D.cert D.G D.plane id Function.injective_id (fun _ _ hh _ => hh)
    0 (by simp)
  have fin : (fun i => D.G.degree (id i) + (D.d i - D.G.degree i)) = D.d := by
    funext i
    exact Nat.add_sub_of_le (dominates D.cert i)
  rw [fin,Multiset.map_zero,add_zero,e] at h
  exact h d eq

end HalfBound
