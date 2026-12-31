import HalfBound.ExactCompletion
import HalfBound.ExactStripReplay

/-! One high vertex. Two bounded ends of a weighted stacked triangulation
are separated by a strip of arbitrary length. Each step in the strip
retires a five and adds one to the apex. -/
namespace HalfBound.Strict
open SparseBoundary StackCert
open private middle_core from HalfBound.ExactMiddle
open private upper_of_completion from HalfBound.ExactCompletion

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace OneCap

/-- x is the number of threes at one end. Each of the k additional
vertices lies outside the open neighbourhood of the apex. -/
def leftEnd : ℕ → ℕ → Code
  | 0, 0 => ⟨2,1,0,[(0,1,1,1),(5,1,1,1),(4,1,1,1)]⟩
  | 0, 1 => ⟨2,1,1,[(0,1,0,1),(0,1,1,1),(5,1,1,1),(4,1,1,1)]⟩
  | 0, 2 => ⟨2,1,1,[(0,1,1,1),(0,1,1,0),(0,1,1,1),(5,1,1,1),(4,1,1,1)]⟩
  | 0, 3 => ⟨2,2,1,[(0,1,1,0),(0,1,1,1),(0,1,1,0),(0,1,1,1),(5,1,1,1),(4,1,1,1)]⟩
  | 1, 0 => ⟨1,1,1,[(0,1,1,1),(5,1,1,1),(4,1,1,1)]⟩
  | _, _ => ⟨1,1,2,[(0,1,1,0),(0,1,1,1),(5,1,1,1),(4,1,1,1)]⟩

def rightEnd : ℕ → ℕ → List Entry
  | 0, 0 => [(0,1,1,1),(1,1,1,0),(0,1,1,2)]
  | 0, 1 => [(0,1,1,1),(1,1,1,1),(0,1,0,1),(0,1,1,2)]
  | 0, 2 => [(0,1,1,1),(1,1,1,0),(0,1,1,1),(0,1,1,1),(0,1,1,2)]
  | 0, 3 => [(0,1,1,1),(1,1,1,0),(0,1,1,1),(0,1,1,0),(0,1,1,1),(0,1,2,2)]
  | 1, 0 => [(0,1,1,1),(1,1,1,1),(0,1,1,1)]
  | _, _ => [(0,1,1,1),(1,1,1,0),(0,1,1,2),(0,1,1,1)]

def low (x k : ℕ) : List ℕ :=
  List.replicate (2*k+x) 5 ++ List.replicate (3-2*x-k) 4 ++ List.replicate x 3

def fee (x k : ℕ) := if k=3 then 2 else if x=1 ∧ k=0 then 0 else 1

theorem possibilities {x k : ℕ} (small : 2*x+k≤3) :
    (x=0 ∧ k=0) ∨ (x=0 ∧ k=1) ∨ (x=0 ∧ k=2) ∨ (x=0 ∧ k=3) ∨
    (x=1 ∧ k=0) ∨ (x=1 ∧ k=1) := by omega

theorem left_shape {x k : ℕ} (small : 2*x+k≤3) :
    (leftEnd x k).result = ⟨4,5,3,low x k,fee x k⟩ := by
  rcases possibilities small with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem right_shape {x k : ℕ} (small : 2*x+k≤3) (d c : ℕ) (t : List ℕ) :
    ∃ l : List ℕ, l.Perm (low x k) ∧
    let s := (rightEnd x k).foldl step ⟨4,d,3,t,c⟩
    s.degrees = l ++ ((d+3)::5::5::t) ∧ s.cost = c+fee x k := by
  rcases possibilities small with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨[4,4,4], by decide, rfl, rfl⟩
  · exact ⟨[5,4,4,5], by decide, rfl, rfl⟩
  · exact ⟨[5,5,4,5,5], by decide, rfl, rfl⟩
  · exact ⟨[5,5,5,5,5,5], by decide, rfl, rfl⟩
  · exact ⟨[5,4,3], by decide, rfl, rfl⟩
  · exact ⟨[5,5,3,5], by decide, rfl, rfl⟩

theorem middle (n d c : ℕ) (t : List ℕ) :
    (List.replicate n ((5,1,1,1) : Entry)).foldl step ⟨4,d,3,t,c⟩ =
    ⟨4,d+n,3,List.replicate n 5 ++ t,c⟩ := by
  induction n generalizing d t with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    change (List.replicate n _).foldl step ⟨4,d+1,3,5::t,c⟩ = _
    rw [ih,show d+1+n=d+n.succ by omega]
    congr 1
    rw [show List.replicate n 5 ++ 5::t=(List.replicate n 5 ++ [5])++t by simp]
    rw [show [5] = List.replicate 1 5 from rfl,← List.replicate_add]

theorem ends {x k l : ℕ} (a : 2*x+k≤3) (b : 2*x+l≤3) (n : ℕ) :
    MPlan (Multiset.replicate (fee x k+fee x l) 2 +
      ({5+n+3} + extrasD (2*x) (6-4*x-k-l) (2*k+2*l+2*x+2+n) 0)) := by
  let p := leftEnd x k
  let q : Code := { p with steps := p.steps ++ List.replicate n (5,1,1,1) ++ rightEnd x l }
  have eq : q.result=(rightEnd x l).foldl step ⟨4,5+n,3,List.replicate n 5 ++ low x k,fee x k⟩ := by
    rw [Code.result]
    change ((p.steps ++ List.replicate n (5,1,1,1)) ++ rightEnd x l).foldl step p.initial = _
    rw [List.foldl_append,List.foldl_append]
    change (rightEnd x l).foldl step ((List.replicate n _).foldl step (leftEnd x k).result) = _
    rw [left_shape a,middle]
  obtain ⟨tail,tailEq,deg,cost⟩ := right_shape b (5+n) (fee x k) (List.replicate n 5 ++ low x k)
  have g := replay q
  rw [eq,deg,cost] at g
  refine ⟨_,?_,g⟩
  simp only [← Multiset.coe_add,Multiset.coe_replicate,← Multiset.cons_coe,
    Multiset.coe_eq_coe.mpr tailEq,← Multiset.singleton_add]
  unfold extrasD low
  rw [show 2*x=x+x by omega,show 6-4*x-k-l=(3-2*x-k)+(3-2*x-l) by omega,
    show 2*k+2*l+(x+x)+2+n=(2*k+x)+(2*l+x)+ (1+1)+n by omega]
  simp only [←Multiset.coe_add,Multiset.coe_replicate,Multiset.replicate_add,
    Multiset.replicate_zero,add_zero,Multiset.replicate_one, two_mul]
  ac_rfl

end OneCap

theorem one_graph {h : List ℕ} (hp : 15 ≤ h.length) (lo : ∀ i ∈ h, 3 ≤ i)
    (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (one : h.length - 2*(h.count 3/2) - h.count 4 - 2*(h.count 5/2) = 1) :
    T h ≤ 4 := by
  obtain ⟨s,x,y,eq,n,vol,hx,hy,lo',_⟩ := middle_core lo sum hg
  have card : s.card=1 := by omega
  obtain ⟨v,rfl⟩ := Multiset.card_eq_one.mp card
  have cap := (lo' v (by simp)).2
  rw [card,Multiset.sum_singleton] at vol
  let e := h.length-1-v
  let k := e/2
  let l := e-k
  have ex : e+4*x+h.count 4=6 := by unfold e; omega
  have a : 2*x+k≤3 := by unfold k; omega
  have b : 2*x+l≤3 := by unfold l k; omega
  have kl : k+l=e := by unfold l k; omega
  have p := OneCap.ends a b (v-8)
  rw [show 5+(v-8)+3=v by omega,show 6-4*x-k-l=h.count 4 by omega,
    show 2*k+2*l+2*x+2+(v-8)=2*y by omega,← eq] at p
  have g := upper_of_completion p
  unfold OneCap.fee at g
  split_ifs at g <;> omega

end HalfBound.Strict
#print axioms HalfBound.Strict.one_graph