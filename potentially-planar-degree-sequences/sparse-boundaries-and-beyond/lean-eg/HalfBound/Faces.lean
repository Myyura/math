import HalfBound.Trace

/-!
# Face-pair certificates for the ordered high vertices

Vertices are labelled 0,...,n-1. A stack has one open triangular face.
Placing vertex n in it joins n to its three corners, retires two of
the new faces permanently and leaves the third open. In a strip step
the two retired faces share the new edge to the retiring vertex. They
are precisely the faces used for the slot on the opposite edge.

Edges and triangles are unordered multisets. This makes the records
independent of orientation, so a reversed use of a face or edge is
also detected as a repeated use.
-/

namespace HalfBound
namespace Faces

abbrev Cell := Multiset ℕ

def edge (a b : ℕ) : Cell := a ::ₘ b ::ₘ 0
def face (a b c : ℕ) : Cell := a ::ₘ b ::ₘ c ::ₘ 0

theorem flip (a b : ℕ) : edge a b = edge b a := Multiset.cons_swap .. 

/-- E is the full edge list. F records the outside and all retired
faces. The only face that may be subdivided further is xyz. -/
inductive Stack : ℕ → ℕ → ℕ → ℕ → List Cell → List Cell → Prop
  | start : Stack 3 0 1 2 [edge 0 1,edge 0 2,edge 1 2] [face 0 1 2]
  | swap {n x y z E F} : Stack n x y z E F → Stack n y x z E F
  | rotate {n x y z E F} : Stack n x y z E F → Stack n z x y E F
  | grow {n x y z E F} : Stack n x y z E F →
      Stack (n+1) y z n (edge x n :: edge y n :: edge z n :: E)
        (face x y n :: face x z n :: F)

/-- End the construction by recording the last open triangle. The
one-vertex and two-vertex graphs use no triangular faces. -/
inductive Plane : ℕ → List Cell → List Cell → Prop
  | one : Plane 1 [] []
  | two : Plane 2 [edge 0 1] []
  | close {n x y z E F} : Stack n x y z E F → Plane n E (face x y z :: F)

/-- In a nonexceptional slot the field opposite records the edge to
replace. The two endpoints of the paid edge are its opposite corners. -/
structure Mark where
  x : ℕ
  y : ℕ
  w : ℕ
  opposite : Option (ℕ × ℕ)

def Mark.slot (r : Mark) := (r.opposite.isNone, r.w)
def paid (p : List Mark) := p.map fun r => edge r.x r.y
def cuts (p : List Mark) := p.flatMap fun r =>
  match r.opposite with
  | none => []
  | some (a,b) => [edge a b]
def pairs (p : List Mark) := p.flatMap fun r =>
  match r.opposite with
  | none => []
  | some (a,b) => [face a r.x b, face a r.y b]

structure Valid (E F : List Cell) (p : List Mark) : Prop where
  edges : paid p ⊆ E
  distinct : (paid p).Nodup
  replaced : cuts p ⊆ E
  once : (cuts p).Nodup
  unused : (cuts p).Disjoint (paid p)
  terminal : pairs p ⊆ F
  disjoint : (pairs p).Nodup

def weight (p : List Mark) (u : ℕ) :=
  (p.map fun r => if u = r.x ∨ u = r.y then r.w else 0).sum

/-- Ordinary degree in E plus all reserved units incident to u. -/
def degree (E : List Cell) (p : List Mark) (u : ℕ) :=
  E.countP (fun e => decide (u ∈ e)) + weight p u

def free (p : List Mark) (u v : ℕ) :=
  edge u v ∉ paid p ∧ edge u v ∉ cuts p

variable {n x y z : ℕ} {E F : List Cell} {p : List Mark}

structure Geometry (n x y z : ℕ) (E F : List Cell) : Prop where
  xn : x<n
  yn : y<n
  zn : z<n
  xy : x≠y
  xz : x≠z
  yz : y≠z
  e₁ : edge x y ∈ E
  e₂ : edge x z ∈ E
  e₃ : edge y z ∈ E
  labels : ∀ e ∈ E, ∀ u ∈ e, u<n
  corners : ∀ f ∈ F, ∀ u ∈ f, u<n
  simple : E.Nodup
  size : E.length + 6 = 3*n
  count : F.length + 5 = 2*n

private theorem fresh {es : List Cell} (old : ∀ e ∈ es, ∀ u ∈ e, u<n)
    {e : Cell} (hn : n ∈ e) : e ∉ es :=
  fun h => Nat.lt_irrefl _ (old e h n hn)

private theorem differ {u v w : ℕ} (ne : u ≠ v) : edge u w ≠ edge v w :=
  fun e => ne ((Multiset.cons_inj_left _).mp e)

theorem Stack.geometry (st : Stack n x y z E F) : Geometry n x y z E F := by
  induction st with
  | start =>
    constructor <;> decide
  | swap _ h =>
    exact ⟨h.yn,h.xn,h.zn,h.xy.symm,h.yz,h.xz,by rw [flip]; exact h.e₁,
      h.e₃,h.e₂,h.labels,h.corners,h.simple,h.size,h.count⟩
  | rotate _ h =>
    exact ⟨h.zn,h.xn,h.yn,h.xz.symm,h.yz.symm,h.xy,
      by rw [flip]; exact h.e₂,by rw [flip]; exact h.e₃,h.e₁,h.labels,h.corners,h.simple,h.size,h.count⟩
  | @grow n x y z E F st h =>
    have hx := h.xn
    have hy := h.yn
    have hz := h.zn
    refine ⟨by omega,by omega,by omega,h.yz,by omega,by omega,
      by simp [h.e₃], by simp, by simp,?_,?_,?_,?_,?_⟩
    · intro e he u hu
      rcases List.mem_cons.mp he with rfl|he
      · simp [edge] at hu; omega
      rcases List.mem_cons.mp he with rfl|he
      · simp [edge] at hu; omega
      rcases List.mem_cons.mp he with rfl|he
      · simp [edge] at hu; omega
      exact Nat.lt_succ_of_lt (h.labels _ he _ hu)
    · intro f hf u hu
      rcases List.mem_cons.mp hf with rfl|hf
      · simp [face] at hu; omega
      rcases List.mem_cons.mp hf with rfl|hf
      · simp [face] at hu; omega
      exact Nat.lt_succ_of_lt (h.corners _ hf _ hu)
    · have new (u) : edge u n ∉ E := fresh h.labels (by simp [edge])
      simp [differ (w:=n) h.xy,differ (w:=n) h.xz,differ (w:=n) h.yz,new,h.simple]
    · simp only [List.length_cons]; have := h.size; omega
    · simp only [List.length_cons]; have := h.count; omega

end Faces

/-- A labelled plane stacking with distinct payment edges, no charge on
any replaced edge, disjoint pairs of actual final faces and exactly the
required degree multiset after accounting for all units. -/
def FaceCert (d : Multiset ℕ) (s : Slots) : Prop :=
  ∃ (n : ℕ) (E F : List Faces.Cell) (p : List Faces.Mark),
    Faces.Plane n E F ∧ E.Nodup ∧
    E.length = (if n < 3 then n*(n-1)/2 else 3*n-6) ∧
    (3 ≤ n → F.length+4 = 2*n) ∧ n = d.card ∧
    Faces.Valid E F p ∧ p.map Faces.Mark.slot = s ∧
    (Multiset.range n).map (Faces.degree E p) = d

namespace Faces

theorem validNil (E F : List Cell) : Valid E F [] := by
  constructor <;> simp [paid,cuts,pairs]

end Faces
open Faces

theorem FaceCert.one : FaceCert (0::ₘ0) [] := by
  refine ⟨1,[],[],[],.one,by decide,by decide,by decide,rfl,validNil _ _,rfl,?_⟩
  rw [Multiset.range_succ]
  simp [degree,weight]

theorem FaceCert.two (w : ℕ) :
    FaceCert ((1+w)::ₘ(1+w)::ₘ0) [(true,w)] := by
  refine ⟨2,[edge 0 1],[],[⟨0,1,w,none⟩],.two,by decide,by decide,by decide,rfl,?_,rfl,?_⟩
  · constructor <;> simp [paid,cuts,pairs]
  · rw [Multiset.range_succ,Multiset.range_succ]
    simp [degree,edge,weight]

namespace Faces

variable {n x y z : ℕ} {E F : List Cell} {p : List Mark}

private theorem available {e : Cell} (t : Valid E F p) (h : e ∉ E) :
    e ∉ paid p ∧ e ∉ cuts p :=
  ⟨fun g => h (t.edges g),fun g => h (t.replaced g)⟩

private theorem Valid.special (v : Valid E F p) (mem : edge x y ∈ E)
    (fresh : free p x y) (w : ℕ) : Valid E F (⟨x,y,w,none⟩::p) := by
  refine ⟨List.cons_subset.mpr ⟨mem,v.edges⟩,
    List.nodup_cons.mpr ⟨fresh.1,v.distinct⟩,v.replaced,v.once,?_,v.terminal,v.disjoint⟩
  exact List.disjoint_cons_right.mpr ⟨fresh.2,v.unused⟩

private theorem Valid.ext (v : Valid E F p) {E' F' : List Cell}
    (es : E ⊆ E') (fs : F ⊆ F') : Valid E' F' p :=
  ⟨List.Subset.trans v.edges es,v.distinct,List.Subset.trans v.replaced es,v.once,v.unused,
    List.Subset.trans v.terminal fs,v.disjoint⟩

abbrev stepE (x y z n : ℕ) (E : List Cell) :=
  edge x n :: edge y n :: edge z n :: E
abbrev stepF (x y z n : ℕ) (F : List Cell) :=
  face x y n :: face x z n :: F

private theorem Valid.grow (v : Valid E F p) (x y z n : ℕ) :
    Valid (stepE x y z n E) (stepF x y z n F) p :=
  v.ext (by intro e h; simp [stepE,h]) (by intro f h; simp [stepF,h])

private theorem oldOpposite (g : Geometry n x y z E F) : edge y z ≠ edge x n := by
  intro eq
  have h : n ∈ edge y z := by rw [eq]; simp [edge]
  exact Nat.lt_irrefl n (g.labels _ g.e₃ _ h)

private theorem Valid.strip (v : Valid E F p) (g : Geometry n x y z E F)
    (clear : free p y z) (w : ℕ) :
    Valid (stepE x y z n E) (stepF x y z n F) (⟨y,z,w,some (x,n)⟩::p) := by
  have old := v.grow x y z n
  have new := available v (show edge x n ∉ E from fresh g.labels (by simp [edge]))
  have unused (u) : face x u n ∉ pairs p := fun h =>
    fresh g.corners (e:=face x u n) (by simp [face]) (v.terminal h)
  have distinct : face x y n ≠ face x z n := by
    intro eq
    exact g.yz ((Multiset.cons_inj_left _).mp ((Multiset.cons_inj_right _).mp eq))
  refine ⟨List.cons_subset.mpr ⟨by simp [stepE,g.e₃],old.edges⟩,
    List.nodup_cons.mpr ⟨clear.1,v.distinct⟩,List.cons_subset.mpr ⟨by simp [stepE],old.replaced⟩,
    List.nodup_cons.mpr ⟨new.2,v.once⟩,?_,?_,?_⟩
  · exact List.disjoint_cons_left.mpr ⟨by
      change edge x n ∉ edge y z :: paid p
      simp [Ne.symm (oldOpposite g),new.1],
      List.disjoint_cons_right.mpr ⟨clear.2,v.unused⟩⟩
  · exact List.cons_subset.mpr ⟨by simp [stepF],List.cons_subset.mpr ⟨by simp [stepF],old.terminal⟩⟩
  · exact List.nodup_cons.mpr ⟨by
      change face x y n ∉ face x z n :: pairs p
      simp [distinct,unused],List.nodup_cons.mpr ⟨unused _,v.disjoint⟩⟩

private theorem fresh_degree (g : Geometry n x y z E F) (v : Valid E F p) :
    degree E p n = 0 := by
  have h : E.countP (fun e => decide (n ∈ e)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro e he
    simp
    exact fun hn => Nat.lt_irrefl n (g.labels _ he _ hn)
  have all : ∀ q ∈ p, n≠q.x ∧ n≠q.y := by
    intro q hq
    have e : edge q.x q.y ∈ E := v.edges (List.mem_map.mpr ⟨q,hq,rfl⟩)
    exact ⟨Nat.ne_of_gt (g.labels _ e _ (by simp [edge])),
      Nat.ne_of_gt (g.labels _ e _ (by simp [edge]))⟩
  rw [degree,h,Nat.zero_add]
  clear v
  induction p with
  | nil => rfl
  | cons q p ih =>
    have a := all q (by simp)
    change (if n=q.x ∨ n=q.y then q.w else 0) + weight p n = 0
    simp [a.1,a.2,ih (fun r hr => all r (by simp [hr]))]

private theorem pay (u : ℕ) (m : Mark) :
    degree E (m::p) u = degree E p u + (if u=m.x ∨ u=m.y then m.w else 0) := by
  simp only [degree,weight,List.map_cons,List.sum_cons]
  omega

private theorem increment (u : ℕ) :
    degree (stepE x y z n E) p u = degree E p u +
      (if u=x ∨ u=n then 1 else 0) + (if u=y ∨ u=n then 1 else 0) +
      (if u=z ∨ u=n then 1 else 0) := by
  simp only [degree,stepE,List.countP_cons,decide_eq_true_eq,edge,
    Multiset.mem_cons,Multiset.notMem_zero,or_false]
  omega

private def Active (a b c : ℕ) (i j k : Bool) (t : Multiset ℕ) (s : Slots) : Prop :=
  ∃ n x y z E F p, Stack n x y z E F ∧ Valid E F p ∧ p.map Mark.slot = s ∧
    (i=true → free p x y) ∧ (j=true → free p x z) ∧ (k=true → free p y z) ∧
    degree E p x = a ∧ degree E p y = b ∧ degree E p z = c ∧
    ∀ f : ℕ → ℕ, (∀ u, u<n → u≠x → u≠y → u≠z → f u = degree E p u) →
      (Multiset.range n).map f = f x ::ₘ f y ::ₘ f z ::ₘ t

variable {a b c : ℕ} {i j k : Bool} {t : Multiset ℕ} {s : Slots}

private theorem start : Active 2 2 2 true true true 0 [] := by
  refine ⟨3,0,1,2,_,_,[],.start,validNil _ _,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [free,paid,cuts]
  · simp [free,paid,cuts]
  · simp [free,paid,cuts]
  · decide
  · decide
  · decide
  · intro f _
    rw [Multiset.range_succ,Multiset.range_succ,Multiset.range_succ]
    simp only [Multiset.map_cons,Multiset.range_zero,Multiset.map_zero]
    rw [Multiset.cons_swap (f 1) (f 0),Multiset.cons_swap (f 2) (f 0),
      Multiset.cons_swap (f 2) (f 1)]

private theorem Active.swap (l : Active a b c i j k t s) :
    Active b a c i k j t s := by
  obtain ⟨n,x,y,z,E,F,p,st,v,slot,l,r,h,dx,dy,dz,account⟩ := l
  refine ⟨n,y,x,z,E,F,p,st.swap,v,slot,?_,h,r,dy,dx,dz,?_⟩
  · intro e; unfold free; rw [flip]; exact l e
  · intro f ok
    rw [account _ (fun u un X Y Z => ok u un Y X Z), Multiset.cons_swap]

private theorem Active.rotate (l : Active a b c i j k t s) :
    Active c a b j k i t s := by
  obtain ⟨n,x,y,z,E,F,p,st,v,slot,l,r,h,dx,dy,dz,account⟩ := l
  refine ⟨n,z,x,y,E,F,p,st.rotate,v,slot,?_,?_,l,dz,dx,dy,?_⟩
  · intro e; unfold free; rw [flip]; exact r e
  · intro e; unfold free; rw [flip]; exact h e
  · intro f ok
    rw [account _ (fun u un X Y Z => ok u un Z X Y),
      Multiset.cons_swap (f y) (f z), Multiset.cons_swap (f x) (f z)]

private theorem Active.payAB (l : Active a b c true j k t s) (w : ℕ) :
    Active (a+w) (b+w) c false j k t ((true,w)::s) := by
  obtain ⟨n,x,y,z,E,F,p,st,v,slot,l,r,h,dx,dy,dz,account⟩ := l
  have g := st.geometry
  refine ⟨n,x,y,z,E,F,_,st,v.special g.e₁ (l rfl) w,by simp [Mark.slot,slot],
    by simp,?_,?_,?_,?_,?_,?_⟩
  · have ne : edge x z ≠ edge x y := by rw [flip x z,flip x y]; exact differ g.yz.symm
    exact fun e => ⟨by
      change edge x z ∉ edge x y :: paid p
      simp [ne,(r e).1],(r e).2⟩
  · have ne : edge y z ≠ edge x y := by rw [flip y z]; exact differ g.xz.symm
    exact fun e => ⟨by
      change edge y z ∉ edge x y :: paid p
      simp [ne,(h e).1],(h e).2⟩
  · simp [pay,dx]
  · simp [pay,dy]
  · simp [pay,dz,g.xz.symm,g.yz.symm]
  · intro f ok
    apply account
    intro u un X Y Z
    simpa [pay,X,Y] using ok u un X Y Z

/-- What can be charged at a single placement of the new vertex.
Across is used only for a payment joining the old and new tips. -/
private inductive Move
  | plain
  | across (w : ℕ)
  | strip (w : ℕ)

private def records (x y z n : ℕ) (p : List Mark) : Move → List Mark
  | .plain => p
  | .across w => ⟨x,n,w,none⟩::p
  | .strip w => ⟨y,z,w,some (x,n)⟩::p

private def Move.cost : Move → ℕ
  | .across w => w
  | _ => 0

private def Move.gain : Move → ℕ
  | .strip w => w
  | _ => 0

private def Move.slots (s : Slots) : Move → Slots
  | .plain => s
  | .across w => (true,w)::s
  | .strip w => (false,w)::s

private def Move.openBC (k : Bool) : Move → Bool
  | .strip _ => false
  | _ => k

private def Move.allowed (k : Bool) : Move → Prop
  | .strip _ => k = true
  | _ => True

private theorem move_degree (m : Move) (u : ℕ) :
    degree (stepE x y z n E) (records x y z n p m) u =
    degree E p u + (if u=x ∨ u=n then 1 else 0) +
      (if u=y ∨ u=n then 1 else 0) + (if u=z ∨ u=n then 1 else 0) +
      (if u=x ∨ u=n then m.cost else 0) + (if u=y ∨ u=z then m.gain else 0) := by
  cases m <;> simp [records,pay,increment,Move.gain,Move.cost]

private theorem move_valid (m : Move) (st : Stack n x y z E F)
    (v : Valid E F p) (h : k=true → free p y z) (permit : m.allowed k) :
    Valid (stepE x y z n E) (stepF x y z n F) (records x y z n p m) ∧
    (m.openBC k = true → free (records x y z n p m) y z) ∧
    free (records x y z n p m) y n ∧ free (records x y z n p m) z n := by
  have g := st.geometry
  have new (u) : free p u n := available v (fresh g.labels (by simp [edge]))
  have ny : edge y n ≠ edge y z := by rw [flip y n,flip y z]; exact differ (Nat.ne_of_gt g.zn)
  have nz : edge z n ≠ edge y z := by rw [flip z n]; exact differ (Nat.ne_of_gt g.yn)
  have nx := differ (w:=n) g.xy.symm
  have nzx := differ (w:=n) g.xz.symm
  cases m with
  | plain => exact ⟨v.grow _ _ _ _,h,new y,new z⟩
  | across w =>
    refine ⟨(v.grow x y z n).special (by simp [stepE]) (new x) w,?_,?_,?_⟩
    · exact fun he => ⟨fun bad => (h he).1 ((List.mem_cons.mp bad).resolve_left
        (oldOpposite g)),(h he).2⟩
    · exact ⟨fun bad => (new y).1 ((List.mem_cons.mp bad).resolve_left nx),(new y).2⟩
    · exact ⟨fun bad => (new z).1 ((List.mem_cons.mp bad).resolve_left nzx),(new z).2⟩
  | strip w =>
    refine ⟨v.strip g (h permit) w,by simp [Move.openBC],?_,?_⟩
    · exact ⟨fun bad => (new y).1 ((List.mem_cons.mp bad).resolve_left ny),
        fun bad => (new y).2 ((List.mem_cons.mp bad).resolve_left nx)⟩
    · exact ⟨fun bad => (new z).1 ((List.mem_cons.mp bad).resolve_left nz),
        fun bad => (new z).2 ((List.mem_cons.mp bad).resolve_left nzx)⟩

private theorem Active.next (l : Active a b c i j k t s)
    (m : Move) (permit : m.allowed k) :
    Active (b+1+m.gain) (c+1+m.gain) (3+m.cost) (m.openBC k) true true
      ((a+1+m.cost)::ₘt) (m.slots s) := by
  obtain ⟨n,x,y,z,E,F,p,st,v,slot,_,_,h,dx,dy,dz,account⟩ := l
  have g := st.geometry
  obtain ⟨v',keep,n₁,n₂⟩ := move_valid m st v h permit
  have X := Nat.ne_of_lt g.xn
  have Y := Nat.ne_of_lt g.yn
  have Z := Nat.ne_of_lt g.zn
  refine ⟨n+1,y,z,n,_,_,_,st.grow,v',?_,keep,fun _ => n₁,fun _ => n₂,?_,?_,?_,?_⟩
  · cases m <;> simp [records,Move.slots,Mark.slot,slot]
  · simp [move_degree,dy,g.xy.symm,Y,g.yz]
  · simp [move_degree,dz,g.xz.symm,Z,g.yz.symm]
  · simp [move_degree,fresh_degree g v,Y.symm,Z.symm]
  · intro f ok
    have before (u) (lt : u<n) (X' : u≠x) (Y' : u≠y) (Z' : u≠z) : f u=degree E p u := by
      have ne := Nat.ne_of_lt lt
      simpa [move_degree,X',Y',Z',ne] using ok u (by omega) Y' Z' ne
    have tip : f x = a+1+m.cost := by
      simpa [move_degree,g.xy,g.xz,X,dx] using
        ok x (Nat.lt_succ_of_lt g.xn) g.xy g.xz X
    rw [Multiset.range_succ,Multiset.map_cons,account f before,tip]
    rw [Multiset.cons_swap (a+1+_) (f y),Multiset.cons_swap (a+1+_) (f z),
      Multiset.cons_swap (f n) (f y),Multiset.cons_swap (f n) (f z)]

private theorem witnessed (tr : Trace a b c i j k t s) : Active a b c i j k t s := by
  induction tr with
  | start => exact start
  | swap _ ih => exact ih.swap
  | ab w _ ih => exact ih.payAB w
  | ac w _ ih => exact (ih.rotate.payAB w).rotate.rotate
  | bc w _ ih => exact (ih.swap.rotate.payAB w).rotate.rotate.swap
  | grow _ ih => exact ih.next .plain trivial
  | cross w _ ih => exact ih.next (.across w) trivial
  | strip w _ ih => exact ih.next (.strip w) rfl

end Faces

/-- Each ordinary slot is charged on a distinct edge whose endpoints
are opposite a pair of terminal faces. No two pairs share a face, and
no edge chosen for replacement receives a payment, even of weight zero. -/
theorem Trace.faces {a b c i j k t s} (tr : Trace a b c i j k t s) :
    FaceCert (a::ₘb::ₘc::ₘt) s := by
  obtain ⟨n,x,y,z,E,F,p,st,v,slot,_,_,_,dx,dy,dz,account⟩ := witnessed tr
  have profile := account (degree E p) (fun _ _ _ _ _ => rfl)
  rw [dx,dy,dz] at profile
  have g := st.geometry
  have size := g.size
  have count := g.count
  have three : 3 ≤ n := by
    have := g.xn
    have := g.yn
    have := g.zn
    have := g.xy
    have := g.xz
    have := g.yz
    omega
  refine ⟨n,E,face x y z :: F,p,.close st,g.simple,?_,?_,?_,?_,slot,profile⟩
  · rw [ite_eq_right (by omega : ¬ n<3)]; omega
  · simp only [List.length_cons]; omega
  · rw [← profile,Multiset.card_map,Multiset.card_range]
  · exact v.ext (by intro _ h; exact h) (fun _ h => List.mem_cons_of_mem _ h)

end HalfBound
