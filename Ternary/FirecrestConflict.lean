import Ternary.FirecrestAccount

/-! The hole bounds are contradictory, including at a common hole. -/
namespace Ternary.Firecrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem hole_bounds (D : Nest) (m : D.L.length=78) :
    240+4552*D.hole≤4552*D.bends ∧ 332*D.bends≤324+616*D.hole := by
  have a : 810≤amountR D := low810 D
  have b : 160≤amountS D := reserve160 D m
  have c : 510≤amountF D := mixed510 D
  have d : amountU D≤329 := cap329 D m
  have := front141 D m
  have := D.visibility
  have := sum_one D
  have := sum_two D
  omega

/-- The first price forces a line hole and the second is too small
even if the central cell is itself a hole. -/
theorem no_nest (D : Nest) (m : D.L.length=78) : False := by
  have := hole_bounds D m
  have := D.hole_le
  omega

end Ternary.Firecrest
