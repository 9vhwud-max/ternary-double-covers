import Ternary.PartridgeBudget

/-! A two-bound reserve for the rear axes. -/
namespace Ternary.Partridge
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem total_reserve (D : Nest) :
    total D.L (fun x => reserve (pairs x) (D.r x)) =
    total D.L D.r+nGap D.L D.a 5+nGap D.L D.b 5+nGap D.L D.c 5+2*C D.L 6 := by
  simp only [C,nGap,← total_scale,← total_plus]
  apply Sora.same; intro x _
  have z : D.r x=bit x D.a+bit x D.b+bit x D.c := back_eq D.order x
  have := Kestrel.bits x D.a; have := Kestrel.bits x D.b; have := Kestrel.bits x D.c
  unfold reserve Chough.gap
  split <;> split <;> split <;> split <;> split <;> omega

theorem three_costs (D : Nest) :
    depth D.L D.a+depth D.L D.b+depth D.L D.c=3*D.L.length+total D.L D.r := by
  simp only [depth_eq,total_plus,total_const]
  have y : total D.L D.r=Goldfinch.S D.L D.a+Goldfinch.S D.L D.b+Goldfinch.S D.L D.c := by
    unfold Goldfinch.S
    rw [← total_plus,← total_plus]
    exact Sora.same (fun x _ => back_eq D.order x)
  unfold Goldfinch.S at y
  omega

/-- Integral rounding at the crossing of two bounds on the *same* rank-six count. -/
theorem reserve160 (D : Nest) (m : D.L.length=78) :
    160≤total D.L (fun x => reserve (pairs x) (D.r x)) := by
  rw [total_reserve]
  have := Chough.axis_price D.cov D.a
  have := Chough.axis_price D.cov D.b
  have := Chough.axis_price D.cov D.c
  have := rear144 D m
  have := three_costs D
  by_cases e : 8≤C D.L 6 <;> omega

end Ternary.Partridge
