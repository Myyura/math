import RingOrder
import TriangleOrder
import SeamOrder

/-!
Concrete orders and the prefix encoding. Given a labelling of the
ordered triangles as the faces of a closed trace, replay every prefix.
The hypotheses identify labels and faces, without an assumed width,
a claimed successful prefix, or a bound on any intermediate degree.
-/
namespace Recognition.DiskOrderCosts
open PlanarDegrees.Frontier PlanarDegrees.Topology SeamOrder
open RevisionDisk.Cycle
variable {v f b : ℕ} [NeZero b]

/-- A faithful labelling of the model triangles as trace faces. Cyclic
rotations, reflections and the order of the three corner labels in the
encoded face do not matter. -/
structure Labelling {α β : Type} (C : ClosedTrace v f) (fn : β → List α)
    (fs : List β) where
  name : α → ℕ
  encode : β → Face
  perm : (fs.map encode).Perm (List.ofFn C.faces)
  inj : Set.InjOn name {x | x ∈ fs.flatMap fn}
  corn : ∀ F ∈ fs, ∀ x ∈ corners (encode F), ∃ a ∈ fn F, name a = x

omit [NeZero b] in
private theorem flatten (ts : List (Tri (U b))) :
    ((ts.flatMap RingOrder.corners : List _) : Multiset _) =
      ((ts : Multiset (Tri (U b))).bind side).map Prod.fst := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have cons : ((t :: ts : List _) : Multiset (Tri (U b))) = t ::ₘ (ts : Multiset (Tri (U b))) := rfl
    rw [List.flatMap_cons,←Multiset.coe_add,ih,cons,Multiset.cons_bind,
      Multiset.map_add]
    rfl

theorem ring_corners (x y : Bits b) :
    (((RingOrder.sweep false x ++ RingOrder.sweep true y).flatMap RingOrder.corners :
      List _) : Multiset _) = names x y := by
  rw [flatten,RingOrder.full]
  rfl

theorem cyclic (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    (hb : 5 ≤ b) (x y : Bits b)
    (L : Labelling C RingOrder.corners (RingOrder.sweep false x ++ RingOrder.sweep true y))
    (i : ℕ) :
    Short (((RingOrder.sweep false x ++ RingOrder.sweep true y).take i).map L.encode)
      (55*b) := by
  let fs := RingOrder.sweep false x ++ RingOrder.sweep true y
  apply mixed_occurrences C terminal RingOrder.corners L.name L.encode (fs.take i) (fs.drop i)
  · rw [List.take_append_drop]; exact L.perm
  · rw [List.take_append_drop]; exact L.inj
  · rw [List.take_append_drop]; exact L.corn
  · rw [List.take_append_drop]
    apply RingOrder.counter_bound hb (x:=x) (y:=y) (List.take_append_drop i fs).symm
    intro a _
    rw [←Multiset.coe_count]
    exact le_of_eq (congrArg (Multiset.count a) (ring_corners x y))

theorem triangular (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    (m : ℕ) (len : ℕ → ℕ → ℕ)
    (L : Labelling C TriangleOrder.corners (TriangleOrder.order m len)) (i : ℕ) :
    Short (((TriangleOrder.order m len).take i).map L.encode) (9 * cost (6*(v+1))) := by
  let fs := TriangleOrder.order m len
  apply mixed_count C terminal TriangleOrder.corners L.name L.encode (fs.take i) (fs.drop i)
  · rw [List.take_append_drop]; exact L.perm
  · rw [List.take_append_drop]; exact L.inj
  · rw [List.take_append_drop]; exact L.corn
  · exact TriangleOrder.mixed_bound m len i

end Recognition.DiskOrderCosts
