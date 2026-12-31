import RevisionDiskTriangle

/-! Paired groups of side faces. There are k=2p groups of r faces;
the two successive numbers of long chains are c and r-c. -/
namespace Recognition.RevisionDisk
open StackedQuota
local notation "Bag" => Multiset ℕ
open Multiset (replicate)
set_option maxHeartbeats 800000

abbrev Word (p r : ℕ) := Fin p → Fin (r+1)
variable {p r : ℕ}

def digit (w : Word p r) (i : ℕ) : ℕ :=
  if h : i < p then (w ⟨i,h⟩).val else 0

theorem digit_le (w : Word p r) (i : ℕ) : digit w i ≤ r := by
  unfold digit
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · omega

def bar (w : Word p r) : Word p r := fun i => ⟨r-(w i).val,by omega⟩

theorem digit_bar (w : Word p r) (i : ℕ) (hi : i < p) :
    digit (bar w) i = r - digit w i := by simp [digit,bar,hi]

def block (a r c : ℕ) : Bag :=
  replicate (r-c) a + replicate c (a+1) + replicate c (a+2) + replicate (r-c) (a+3)

def letters (w : Word p r) : ℕ → Bag
| 0 => 0
| i+1 => letters w i + block (10*p+2+4*i) r (digit w i)

def pool (p r : ℕ) : ℕ → Bag
| 0 => 0
| i+1 =>
  let a := 10*p+2+4*i
  pool p r i + (replicate r a + replicate r (a+1) + replicate r (a+2) + replicate r (a+3))

theorem block_pair (a r c : ℕ) (hc : c ≤ r) :
    block a r c + block a r (r-c) =
      replicate r a + replicate r (a+1) + replicate r (a+2) + replicate r (a+3) := by
  unfold block
  rw [show r-(r-c)=c by omega]
  conv_rhs => rw [show r = r-c+c by omega]
  simp only [Multiset.replicate_add]
  ac_rfl

theorem paired (w : Word p r) (t : ℕ) (ht : t ≤ p) :
    letters w t + letters (bar w) t = pool p r t := by
  induction t with
  | zero => simp [letters,pool]
  | succ t ih =>
    rw [letters, letters, add_add_add_comm, ih (by omega),
        digit_bar w t ht, block_pair _ _ _ (digit_le _ _)]
    rfl

theorem letters_pos (w : Word p r) (t : ℕ) : ∀ a ∈ letters w t, 0 < a := by
  induction t with
  | zero => simp [letters]
  | succ t ih =>
    intro a ha
    rw [letters,Multiset.mem_add] at ha
    rcases ha with h|h
    · exact ih _ h
    · simp only [block,Multiset.mem_add,Multiset.mem_replicate] at h
      omega

theorem count_letter (w : Word p r) (t i : ℕ) :
    (letters w t).count (10*p+2+4*i+1) = if i<t then digit w i else 0 := by
  induction t with
  | zero => simp [letters]
  | succ t ih =>
    simp only [letters,block,Multiset.count_add,Multiset.count_replicate,ih]
    by_cases h : i=t <;> try subst i
    all_goals split_ifs <;> omega

theorem letters_inj {w v : Word p r} (h : letters w p = letters v p) : w=v := by
  funext i
  have e := congrArg (Multiset.count (10*p+2+4*i.val+1)) h
  rw [count_letter,count_letter] at e
  simpa [digit,i.isLt,Fin.ext_iff] using e

theorem block_sum (a r c : ℕ) (hc : c ≤ r) : (block a r c).sum = r*(2*a+3) := by
  simp only [block,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul]
  calc
    _ = (r-c+c)*(2*a+3) := by ring
    _ = _ := by rw [Nat.sub_add_cancel hc]

theorem stats (w : Word p r) (t : ℕ) :
    (letters w t).card = 2*r*t ∧ (letters w t).sum = r*t*(20*p+3+4*t) := by
  induction t with
  | zero => simp [letters]
  | succ t ih =>
    rw [letters,Multiset.card_add,Multiset.sum_add,ih.1,ih.2,block_sum _ _ _ (digit_le _ _)]
    constructor
    · have := digit_le w t
      simp only [block,Multiset.card_add,Multiset.card_replicate,Nat.mul_succ]
      omega
    · ring

def fixed (p r : ℕ) : Bag := common (2*r*p) (r*p*(24*p+3))

def profile (w : Word p r) : Bag := fixed p r + code (letters w p)

def target (p r : ℕ) : Bag :=
  let q := quota (2*r*p)
  seam q q + (fixed p r + fixed p r + code (pool p r p))

theorem profile_eq (w : Word p r) : profile w = interior (letters w p) := by
  simp only [profile,interior,fixed,(stats w p).1,(stats w p).2]
  rw [show 20*p+3+4*p = 24*p+3 by omega]

theorem profile_size (w : Word p r) :
    (profile w).card = 48*r*p^2+14*r*p := by
  rw [profile_eq,size_interior,(stats w p).1,(stats w p).2]; ring

theorem profile_rule (w : Word p r) : Rule (quota (2*r*p)) (profile w) := by
  rw [profile_eq,←(stats w p).1]
  exact strip _ (letters_pos _ _)

theorem code_add (L R : Bag) : code (L+R) = code L + code R := by
  simp only [code,Multiset.map_add]
  ac_rfl

theorem glue_eq (w : Word p r) :
    target p r = seam (quota (2*r*p)) (quota (2*r*p)) + profile (bar w) + profile w := by
  unfold target profile
  rw [← paired w p le_rfl,code_add]
  ac_rfl

theorem target_size (p r : ℕ) : (target p r).card = 96*r*p^2+28*r*p+3 := by
  let w : Word p r := fun _ => 0
  rw [glue_eq w]
  simp only [Multiset.card_add,profile_size,seam,Multiset.coe_card,List.length_cons,List.length_nil]
  ring

/-- Incompatibility even when the corner degrees are allowed to be arbitrary. -/
theorem compatible_iff (w v : Word p r) :
    (∃ U : Bag, U.card = 3 ∧ U + profile (bar v) + profile w = target p r) ↔ w = v := by
  constructor
  · rintro ⟨U,_,e⟩
    rw [glue_eq v] at e
    have h : profile w + U = profile v + seam (quota (2*r*p)) (quota (2*r*p)) := by
      apply add_right_cancel (b:=profile (bar v))
      calc
        _ = U + profile (bar v) + profile w := by ac_rfl
        _ = _ := e
        _ = _ := by ac_rfl
    unfold profile at h
    rw [add_assoc,add_assoc] at h
    exact letters_inj (decode_small ((stats w p).1.trans (stats v p).1.symm)
      ((stats w p).2.trans (stats v p).2.symm) (by simp [seam]) (add_left_cancel h))
  · rintro rfl
    exact ⟨_,by simp [seam],(glue_eq _).symm⟩

theorem positive_size (hp : 0 < p) (hr : 0 < r) (w : Word p r) :
    0 < (profile w).card := by
  rw [profile_size]
  have : 0 < 14*r*p := Nat.mul_pos (Nat.mul_pos (by decide) hr) hp
  omega

theorem target_stacked (hp : 0 < p) (hr : 0 < r) (w : Word p r) :
    ∃ ds : List Nat, (ds : Bag) = target p r ∧ HasStackedRealization ds := by
  apply StackedHistory.accepted_has_stacked
  rw [glue_eq w]
  exact glued (profile_rule _) (profile_rule _) (positive_size hp hr w)

def row (w : Word p r) : StackedTable.Record := ⟨quota (2*r*p),profile w⟩

theorem row_mem (hp : 0 < p) (hr : 0 < r) (w : Word p r) :
    row w ∈ (StackedTable.table (target p r) ((target p r).card-4)).rows := by
  apply StackedTable.complete (profile_rule _)
  · rw [glue_eq w]
    exact Multiset.le_add_left .. 
  · rw [glue_eq w]
    have := positive_size hp hr (bar w)
    simp only [Multiset.card_add,seam,Multiset.coe_card,List.length_cons,List.length_nil]
    omega

theorem row_inj : Function.Injective (row (p:=p) (r:=r)) := by
  intro w v h
  have eq := congrArg StackedTable.Record.profile h
  change profile w = profile v at eq
  apply (compatible_iff w v).mp
  rw [eq]
  exact ⟨_,by simp [seam], (glue_eq _).symm⟩

theorem table_lower (hp : 0 < p) (hr : 0 < r) :
    (r+1)^p ≤ (StackedTable.table (target p r) ((target p r).card-4)).rows.length := by
  let S := (StackedTable.table (target p r) ((target p r).card-4)).rows
  have h : (Finset.univ.image (row (p:=p) (r:=r))) ⊆ S.toFinset := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (row_mem hp hr w)
  have bound := (Finset.card_le_card h).trans (List.toFinset_card_le S)
  rw [Finset.card_image_of_injective _ row_inj,Finset.card_univ] at bound
  simpa [Word,Fintype.card_fun] using bound
end Recognition.RevisionDisk
