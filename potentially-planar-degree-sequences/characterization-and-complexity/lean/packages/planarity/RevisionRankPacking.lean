import Reduction
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Finset.Powerset
import Listing
import Mathlib.Algebra.BigOperators.Intervals
/-! Corollary 3.4, packing part. The elements of the subsets here are numbered
from zero. The item weights below use one-based indices. -/
namespace Recognition.RevisionRank
open Reduction Finset

def weight (s : Finset ℕ) := ∑ i ∈ s, i

def subsetClass (k a : ℕ) :=
  ((range (2*k)).powersetCard k).filter fun s => weight s = a

theorem member {s : Finset ℕ} {k a : ℕ} (hs : s ∈ subsetClass k a) :
    s ⊆ range (2*k) ∧ s.card = k ∧ weight s = a := by
  simpa [subsetClass,and_assoc] using hs

private theorem min_weight {s : Finset ℕ} {k : ℕ} (size : s.card = k) :
    weight (range k) ≤ weight s := by
  let c := range k ∩ s
  have cs : c ⊆ s := inter_subset_right
  have cr : c ⊆ range k := inter_subset_left
  have ce : (range k \ c).card = (s \ c).card := by
    rw [card_sdiff_of_subset cr,card_sdiff_of_subset cs,card_range,size]
  unfold weight
  rw [←sum_sdiff cr,←sum_sdiff cs]
  refine Nat.add_le_add_right ?_ _
  calc
    _ ≤ ∑ _i ∈ range k \ c, k :=
      sum_le_sum (fun i h => (mem_range.mp (mem_sdiff.mp h).1).le)
    _ = ∑ _i ∈ s \ c, k := by simp [ce]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      exact Nat.le_of_not_gt fun lt =>
        (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨mem_range.mpr lt,(mem_sdiff.mp hi).1⟩)

private theorem weight_bounds {s : Finset ℕ} {k : ℕ}
    (hs : s ∈ (range (2*k)).powersetCard k) :
    weight s ∈ Icc (weight (range k)) (weight (range k)+k^2) := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hs
  have cc : (range (2*k) \ s).card = k := by
    rw [card_sdiff_of_subset sub,card_range,size]; omega
  have total : weight (range (2*k) \ s) + weight s = weight (range (2*k)) :=
    sum_sdiff sub
  have double : weight (range (2*k)) = 2 * weight (range k) + k^2 := by
    unfold weight
    rw [two_mul k,sum_range_add]
    rw [Finset.sum_add_distrib (f:=fun _ => k) (g:=fun i => i)]; simp only [sum_const,card_range,smul_eq_mul]
    ring
  exact mem_Icc.mpr ⟨min_weight size, by have := min_weight cc; omega⟩

theorem large_fiber (k : ℕ) :
    ∃ a, k.centralBinom ≤ (k^2+1) * (subsetClass k a).card := by
  let t := Icc (weight (range k)) (weight (range k)+k^2)
  obtain ⟨a,_,best⟩ := exists_max_image t (fun j => (subsetClass k j).card)
    (by exact ⟨weight (range k),mem_Icc.mpr ⟨le_rfl,by omega⟩⟩)
  have e : t.card = k^2+1 := by simp [t,Nat.card_Icc]; omega
  let s := (range (2*k)).powersetCard k
  have cnt := sum_card_fiberwise_eq_card_filter s t weight
  rw [filter_true_of_mem (fun i h => weight_bounds h),show s.card = k.centralBinom by
      simp [s,Nat.centralBinom]] at cnt
  refine ⟨a,?_⟩
  calc
    _ = ∑ j ∈ t, (subsetClass k j).card := cnt.symm
    _ ≤ ∑ _j ∈ t, (subsetClass k a).card := sum_le_sum best
    _ = _ := by simp [e]

private theorem cubic_bound {k : ℕ} (hk : 12 ≤ k) : k*(k^2+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have q : k^2 ≥ 12*k := by nlinarith
    nlinarith [Nat.mul_le_mul_left (k^2) hk]

theorem exponential_fiber {k : ℕ} (hk : 12 ≤ k) :
    ∃ a, 2^k ≤ (subsetClass k a).card := by
  obtain ⟨a,bound⟩ := large_fiber k
  have strict := Nat.four_pow_lt_mul_centralBinom k (by omega)
  have step := calc
    2^k * 2^k = 4^k := by rw [←mul_pow]; rfl
    _ < k * k.centralBinom := strict
    _ ≤ k * ((k^2+1) * (subsetClass k a).card) := Nat.mul_le_mul_left _ bound
    _ ≤ 2^k * (subsetClass k a).card := by
      rw [←mul_assoc]; exact Nat.mul_le_mul_right _ (cubic_bound hk)
  exact ⟨a,(Nat.lt_of_mul_lt_mul_left step).le⟩

end Recognition.RevisionRank

namespace Recognition.RevisionRank
open Reduction Finset

def small (k i : ℕ) := 13*k + 1 + i
def middle (k i : ℕ) := 19*k - 1 - i

noncomputable def items (k : ℕ) (s t : Finset ℕ) :=
  s.toList.map (small k) ++ t.toList.map (middle k) ++ List.replicate k (20*k)

noncomputable def source (k : ℕ) (s t : Finset ℕ) : Instance := ⟨items k s t,k,52*k⟩

variable {k a : ℕ} {s t : Finset ℕ}

theorem index_lt (hs : s ∈ subsetClass k a) {i : ℕ} (hi : i ∈ s.toList) : i < 2*k :=
  mem_range.mp ((member hs).1 (mem_toList.mp hi))

theorem lists_len (hs : s ∈ subsetClass k a) : s.toList.length = k :=
  (length_toList _).trans (member hs).2.1

theorem items_valid (hk : 0 < k) (hs : s ∈ subsetClass k a) (ht : t ∈ subsetClass k a) :
    Valid (source k s t) := by
  change 0<k ∧ (items k s t).length = 3*k ∧ (items k s t).sum = k*(52*k) ∧
    ∀ w ∈ items k s t, 52*k < 4*w ∧ 2*w < 52*k
  refine ⟨hk,?_,?_,?_⟩
  · simp only [items,List.length_append,List.length_map,List.length_replicate,lists_len hs,lists_len ht]
    omega
  · have hsmall : (s.toList.map (small k)).sum = k*(13*k+1) + a := by
      unfold small
      rw [List.sum_map_add (f:=fun _ => 13*k+1) (g:=fun i => i)]
      simp only [List.map_id',List.map_const',List.sum_replicate,lists_len hs,smul_eq_mul,sum_toList]
      exact congrArg _ (member hs).2.2
    have hmiddle : (t.toList.map (middle k)).sum + a = k*(19*k-1) := by
      have e : t.toList.sum = a := by rw [sum_toList]; exact (member ht).2.2
      rw [←e]
      have h : (t.toList.map (middle k)).sum + t.toList.sum =
          (t.toList.map (fun _ => 19*k-1)).sum := by
        have he : t.toList.map (fun i => middle k i + i) = t.toList.map (fun _ => 19*k-1) := by
          apply List.map_congr_left
          intro i hi
          have := index_lt ht hi
          unfold middle
          omega
        rw [←he,List.sum_map_add (f:=middle k) (g:=fun i => i),List.map_id']
      rw [h,List.map_const',List.sum_replicate,lists_len ht,smul_eq_mul]
    simp only [items,List.sum_append,List.sum_replicate,smul_eq_mul,hsmall]
    have eq : k*(13*k+1)+k*(19*k-1)+k*(20*k) = k*(52*k) := by
      rw [←Nat.mul_add,←Nat.mul_add]; congr 1; omega
    omega
  · intro w h
    simp only [items,List.mem_append,List.mem_map,List.mem_replicate] at h
    rcases h with (⟨i,h,rfl⟩|⟨i,h,rfl⟩)|⟨_,rfl⟩
    · have := index_lt hs h; unfold small; omega
    · have := index_lt ht h; unfold middle; omega
    · omega

private def decorate (f : Fin k → ℕ) : List (Fin k × ℕ) :=
  List.ofFn fun i => (i,f i)

private theorem decorate_value (f : Fin k → ℕ) :
    (decorate f).map Prod.snd = List.ofFn f := by rw [decorate,List.map_ofFn]; rfl

private theorem decorate_bin (f : Fin k → ℕ) (r : Fin k) :
    binWeights (decorate f) r = [f r] := by
  unfold decorate binWeights
  rw [List.ofFn_eq_map,List.filter_map]
  have e : (List.finRange k).filter (fun i => i == r) = [r] := by
    rw [List.filter_beq,(List.nodup_finRange _).count_of_mem (List.mem_finRange _)]
    rfl
  change (((List.finRange k).filter (fun i => i == r)).map (fun i => (i,f i))).map Prod.snd = _
  rw [e]; rfl

private theorem bins_append (u v : List (Fin k × ℕ)) (r : Fin k) :
    binWeights (u++v) r = binWeights u r ++ binWeights v r := by simp [binWeights]

private theorem diagonal (hs : s ∈ subsetClass k a) : ThreePartition (source k s s) := by
  let ix (i : Fin k) := s.toList.get (i.cast (lists_len hs).symm)
  have ixEq : List.ofFn ix = s.toList := by
    rw [←List.ofFn_congr (lists_len hs) s.toList.get,List.ofFn_get]
  let f (i : Fin k) := small k (ix i)
  let g (i : Fin k) := middle k (ix i)
  let h (_ : Fin k) := 20*k
  unfold ThreePartition source
  dsimp only
  refine ⟨decorate f ++ decorate g ++ decorate h,?_,?_⟩
  · change _ = s.toList.map (small k) ++ s.toList.map (middle k) ++ List.replicate k (20*k)
    rw [List.map_append,List.map_append,decorate_value,decorate_value,decorate_value,
      ←ixEq,List.map_ofFn,List.map_ofFn,←List.ofFn_const k (20*k)]
    rfl
  · intro r
    change (binWeights _ r).sum = 52*k ∧ (binWeights _ r).length = 3
    rw [bins_append,bins_append,decorate_bin,decorate_bin,decorate_bin]
    have bound : ix r < 2*k := index_lt hs (List.get_mem _ _)
    simp [f,g,h,small,middle]
    omega

private theorem count_bins (d : List (Fin k × ℕ)) (z : ℕ) :
    (∑ i, (binWeights d i).count z) = (d.map Prod.snd).count z := by
  induction d with
  | nil => simp [binWeights]
  | cons p d ih =>
    obtain ⟨r,v⟩ := p
    have e (i : Fin k) : (binWeights ((r,v)::d) i).count z =
        (binWeights d i).count z + if r=i then (if v=z then 1 else 0) else 0 := by
      by_cases h : r=i <;> simp [binWeights,h,List.count_cons]
    simp_rw [e]
    rw [sum_add_distrib, ih, sum_ite_eq]
    simp [List.count_cons]

private theorem bin_mem {d : List (Fin k × ℕ)} {i : Fin k} {x : ℕ} (hx : x ∈ binWeights d i) :
    x ∈ d.map Prod.snd := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨p,(List.mem_filter.mp hp).1,rfl⟩

/-- There are as many heavy items as bins. Two in one bin leave room for
less than the minimum third weight. -/
private theorem has_heavy (hk : 0 < k) (hs : s ∈ subsetClass k a) (ht : t ∈ subsetClass k a)
    (d : List (Fin k × ℕ)) (he : d.map Prod.snd = items k s t)
    (bins : ∀ i, (binWeights d i).sum = 52*k ∧ (binWeights d i).length = 3) (r : Fin k) :
    20*k ∈ binWeights d r := by
  have total : k ≤ ∑ i, (binWeights d i).count (20*k) := by
    rw [count_bins,he,items,List.count_append,List.count_replicate]
    simp
  have ub (i : Fin k) : (binWeights d i).count (20*k) ≤ 1 := by
    have low (x) (hx : x ∈ binWeights d i) : 52*k < 4*x := by
      have hm := bin_mem hx
      rw [he] at hm
      exact ((items_valid hk hs ht).2.2.2 x hm).1
    obtain ⟨u,v,w,h⟩ := List.length_eq_three.mp (bins i).2
    have eq := (bins i).1
    rw [h] at low eq ⊢
    have hu := low u (by simp)
    have hv := low v (by simp)
    have hw := low w (by simp)
    simp only [List.sum_cons,List.sum_nil] at eq
    simp only [List.count_cons,List.count_nil,beq_iff_eq]
    split_ifs <;> omega
  apply List.count_pos_iff.mp
  by_contra! bad
  have lt : (∑ i, (binWeights d i).count (20*k)) < ∑ _i : Fin k, 1 :=
    sum_lt_sum (fun i _ => ub i) ⟨r,mem_univ _,by omega⟩
  simp at lt
  omega

private theorem complement {i : ℕ} (hi : i < 2*k) {l : List ℕ}
    (hl : l.sum = 52*k ∧ l.length = 3) (hs : small k i ∈ l) (hh : 20*k ∈ l) :
    middle k i ∈ l := by
  obtain ⟨u,v,w,h⟩ := List.length_eq_three.mp hl.2
  subst l
  have := hl.1
  simp only [List.mem_cons,List.not_mem_nil,or_false,small,middle,List.sum_cons,List.sum_nil]
    at hs hh this ⊢
  omega

/-- A small weight forces the uniquely matching middle weight in its bin. -/
theorem source_iff (hk : 0 < k) (hs : s ∈ subsetClass k a) (ht : t ∈ subsetClass k a) :
    ThreePartition (source k s t) ↔ s=t := by
  refine ⟨?_, by rintro rfl; exact diagonal hs⟩
  unfold ThreePartition source
  dsimp only
  rintro ⟨d,he,bins⟩
  apply eq_of_subset_of_card_le _ (by rw [(member hs).2.1,(member ht).2.1])
  intro i hi
  have il := index_lt hs (mem_toList.mpr hi)
  have hm : small k i ∈ d.map Prod.snd := by
    rw [he]; simp only [items,List.mem_append]
    exact .inl (.inl (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩))
  obtain ⟨⟨r,v⟩,hp,hv⟩ := List.mem_map.mp hm
  have hm' : small k i ∈ binWeights d r :=
    List.mem_map.mpr ⟨(r,v),List.mem_filter.mpr ⟨hp,by simp⟩,hv⟩
  have med := bin_mem (complement il (bins r) hm' (has_heavy hk hs ht d he bins r))
  rw [he] at med
  simp only [items,List.mem_append,List.mem_map,List.mem_replicate] at med
  rcases med with (⟨j,hj,h⟩|⟨j,hj,h⟩)|⟨_,h⟩
  · have := index_lt hs hj; unfold middle small at h; omega
  · have := index_lt ht hj
    unfold middle at h
    have : i=j := by omega
    exact this.symm ▸ mem_toList.mp hj
  · unfold middle at h; omega

end Recognition.RevisionRank
