import Std

/-!
# Exact payments in strips

A slot supplies two degrees at each end for each pair of threes or fives,
one for each four and one for each spare two. Each pair of fives uses one
additional two. A strip with internal vertices must have two cubic ends.
The old face flags are retained so the same certificate can be consumed.
-/
namespace HalfBound

inductive StripSpend : List (Bool × Nat) → Nat → Nat → Nat → Nat → Prop
  | nil : StripSpend [] 0 0 0 0
  | cons {s : List (Bool × Nat)} {a b c t : Nat} (flag : Bool) (x y z r : Nat)
      (ok : x = 0 → y = 0 ∧ z = 0) (rest : StripSpend s a b c t) :
      StripSpend ((flag,2*x+y+2*z+r)::s) (2*x+a) (y+b) (2*z+c) (r+z+t)

theorem StripSpend.split {s : List (Bool × Nat)} {A B C T k : Nat} {flag : Bool}
    (sp : StripSpend ((flag,k)::s) A B C T) :
    ∃ x y z r a b c t : Nat, (x = 0 → y = 0 ∧ z = 0) ∧
      StripSpend s a b c t ∧ 2*x+y+2*z+r=k ∧
      2*x+a=A ∧ y+b=B ∧ 2*z+c=C ∧ r+z+t=T := by
  cases sp with
  | cons _ x y z r ok rest =>
    exact ⟨x,y,z,r,_,_,_,_,ok,rest,rfl,rfl,rfl,rfl,rfl⟩


namespace StripSpend

def longs : List (Bool × Nat) → Nat
  | [] => 0
  | (_,k)::s => (if 2 ≤ k then 1 else 0) + longs s

def width : List (Bool × Nat) → Nat
  | [] => 0
  | (_,k)::s => (if 2 ≤ k then k else 0) + width s

def pairs : List (Bool × Nat) → Nat
  | [] => 0
  | (_,k)::s => k/2 + pairs s

theorem bounds (s : List (Bool × Nat)) :
    longs s ≤ pairs s ∧ 2 * pairs s ≤ width s ∧
    (s.map Prod.snd).sum ≤ 2 * pairs s + s.length ∧
    (s.map Prod.snd).sum + longs s ≤ width s + s.length ∧
    longs s ≤ s.length ∧
    (longs s = 0 → width s = 0) := by
  induction s with
  | nil => simp [pairs,longs,width]
  | cons head s ih =>
    obtain ⟨f,j⟩ := head
    rw [pairs,longs,width,List.map_cons,List.sum_cons,List.length_cons]
    simp only
    split <;> omega

private theorem join {s : List (Bool × Nat)} {x b y : Nat} (flag : Bool)
    {k u v w a c d : Nat} (h : 2*u+v+2*w ≤ k) (ok : u = 0 → v = 0 ∧ w = 0)
    (hx : u+a=x) (hb : v+c=b) (hy : w+d=y)
    (tail : ∃ t, StripSpend s (2*a) c (2*d) t ∧ t+2*a+c+d=(s.map Prod.snd).sum) :
    ∃ t, StripSpend ((flag,k)::s) (2*x) b (2*y) t ∧
      t+2*x+b+y=(((flag,k)::s).map Prod.snd).sum := by
  obtain ⟨t,sp,eq⟩ := tail
  let r := k-(2*u+v+2*w)
  have ek : 2*u+v+2*w+r=k := by unfold r; omega
  have out := StripSpend.cons flag u v w r ok sp
  rw [ek,show 2*u+2*a=2*x by omega,hb,show 2*w+2*d=2*y by omega] at out
  exact ⟨_,out,by simp only [List.map_cons,List.sum_cons]; omega⟩

/-- Two types of indivisible pairs and a divisible supply of fours.
The first long slot takes as many pairs as possible after reserving
one cubic pair in each remaining long slot. It then takes as many
fours as fit in its unused width. -/
theorem of_capacity {s : List (Bool × Nat)} {x b y : Nat}
    (doubles : x+y ≤ pairs s) (space : 2*x+b+2*y ≤ width s)
    (seeds : longs s ≤ x ∨ b+2*y=0) :
    ∃ t, StripSpend s (2*x) b (2*y) t ∧ t+2*x+b+y=(s.map Prod.snd).sum := by
  induction s generalizing x b y with
  | nil =>
    simp only [width] at space
    obtain ⟨rfl,rfl,rfl⟩ : x = 0 ∧ b = 0 ∧ y = 0 := by omega
    exact ⟨0,.nil,rfl⟩
  | cons head s ih =>
    obtain ⟨flag,k⟩ := head
    rw [pairs] at doubles
    rw [longs] at seeds
    rw [width] at space
    obtain ⟨hp,hw,_⟩ := bounds s
    by_cases short : k < 2
    · simp only [ite_eq_right (Nat.not_le.mpr short)] at space seeds
      exact join (u:=0) (v:=0) (w:=0) flag (by omega) (by omega)
        (Nat.zero_add x) (Nat.zero_add b) (Nat.zero_add y)
        (ih (by omega) (by omega) (by omega))
    simp only [ite_eq_left (Nat.le_of_not_gt short)] at space seeds
    by_cases plain : b+2*y = 0
    · let u := min (k/2) x
      have ub : u ≤ x ∧ 2*u ≤ k ∧ (x ≤ u ∨ k/2 ≤ u) := by unfold u; omega
      have cap : x-u ≤ pairs s := by omega
      have enough : 2*(x-u) ≤ width s := by omega
      exact join (u:=u) (v:=0) (w:=0) flag (by omega) (by omega)
        (show u+(x-u)=x by omega) (Nat.zero_add b) (Nat.zero_add y)
        (ih (by omega) (by omega) (by omega))
    have sx : 1 + longs s ≤ x := seeds.resolve_right plain
    let m := min (k/2) (x+y-longs s)
    let u := min m (x-longs s)
    let w := m-u
    let v := min (k-2*m) b
    have hm : 1 ≤ m ∧ 2*m ≤ k ∧ m+longs s ≤ x+y ∧ x+y ≤ m+pairs s := by
      unfold m; omega
    have hu : 1 ≤ u ∧ u+longs s ≤ x ∧ w ≤ y ∧ u+w=m := by unfold w u; omega
    have hv : v ≤ b ∧ v+2*m ≤ k ∧ 2*(x-u)+(b-v)+2*(y-w) ≤ width s := by unfold v; omega
    exact join (u:=u) (v:=v) (w:=w) flag (by omega) (by omega)
      (show u+(x-u)=x by omega) (show v+(b-v)=b by omega)
      (show w+(y-w)=y by omega) (ih (by omega) hv.2.2 (by omega))

end StripSpend

/-- The capacity estimate includes the borderline case of one more edge
than x-y. At least one slot is long whenever x>0 and the width matters.
If only threes are prescribed, long slots need not all be used. -/
theorem strip_pack {s : List (Bool × Nat)} {x b y : Nat}
    (units : (s.map Prod.snd).sum = 3*x+b+y)
    (room : s.length+y ≤ x+1)
    (seeds : s.length ≤ x ∨ b+2*y=0) :
    StripSpend s (2*x) b (2*y) x := by
  have h := StripSpend.bounds s
  have doubles : x+y ≤ StripSpend.pairs s := by omega
  have space : 2*x+b+2*y ≤ StripSpend.width s := by
    by_cases no : StripSpend.longs s = 0
    · by_cases z : s = []
      · rw [z] at units
        simp only [List.map_nil,List.sum_nil] at units
        omega
      have : 1 ≤ s.length := List.length_pos_iff.mpr z
      omega
    omega
  obtain ⟨t,sp,eq⟩ := StripSpend.of_capacity doubles space (by omega)
  rwa [show t=x by omega] at sp

end HalfBound

