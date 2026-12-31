import SparseBoundary.GraphContractionLayer11

/-! The regular remainder block is an icosahedron. Its thirty contractions
all have certificates into entry 190 of the eleven-vertex table. Codes
are checked by the Lean kernel in both directions along every edge. -/
namespace HalfBound
open SparseBoundary Graph

set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def ico : Graph 12 := ⟨0x1f003f31989930e65⟩
private def rows : Array (Nat × Nat) :=
#[(190,0x56a827934100), (0,0), (190,0x5628a9743001), (0,0), (0,0), (190,0x568a97230014), (190,0x569a82703410), (0,0), (0,0), (190,0x5679a8200341), (190,0x37648a012590), (190,0x37a846052109), (0,0), (0,0), (0,0), (0,0), (190,0x3748a0625901), (190,0x378460a21095), (0,0), (0,0), (190,0x9475a0028361), (0,0), (0,0), (190,0x378a06459012), (190,0x37460a810952), (0,0), (0,0), (190,0x945a00783612), (0,0), (0,0), (0,0), (190,0x37a064890125), (190,0x3760a8409521), (0,0), (0,0), (190,0x94a007536128), (190,0x370a84695210), (0,0), (0,0), (0,0), (190,0x370648a01259), (190,0x940a57038216), (0,0), (0,0), (190,0x9400a5763821), (190,0x80a524397160), (190,0x805243a71609), (190,0x8025a3479061), (190,0x8043a5260971), (190,0x803a52409716), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (190,0x263a9048571), (190,0x23a90685714), (190,0x2a906357148), (190,0x29063a71485), (190,0x209a3675841), (0,0)]

theorem icosa : Planaric (List.replicate 12 5) := by
  have hp : ico.Planar :=
    planar_of_step_check (rows := rows) (by decide) ContractionLayer11.known (by decide +kernel)
  have deg : List.ofFn ico.degree = List.replicate 12 5 := by decide +kernel
  rw [← deg]
  exact planaric_profile hp

end HalfBound
