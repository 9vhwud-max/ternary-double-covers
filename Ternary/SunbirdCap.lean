import Ternary.SunbirdPrice

/-! Rank six and the rounded cap on the tax at size 78. -/
namespace Ternary.Sunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem seven_masks (h : Double L) (m : L.length=78) (z : Six s t j a b c) :
    7≤C L 6 := by
  have := gaps_six z L
  have := Chough.widths z L
  have := axis_price h s; have := axis_price h t; have := axis_price h j
  have := axis_price h a; have := axis_price h b; have := axis_price h c
  have y := (Chough.limit h).1
  unfold Chough.account at y
  omega

/-- Even before assuming a second mark, the tax and the four cuts
cannot simultaneously have costs 38 and 232 if j is unmarked. -/
theorem cap37 (h : Double L) (m : L.length=78) (z : Six s t j a b c)
    (y : ¬Ready L j) (q : 232≤cuts4 L s t a b) :
    tax L s t j a b c ≤37 := by
  have p := quiet_depth h y
  rw [depth_eq,total_plus,total_const] at p
  have w := tax_price z L
  unfold Goldfinch.S at w
  have := seven_masks h m z
  have := centre_rate h c
  have := Palmchat.lower_PL L h
  have v : total L (fun x => 2^pairs x)=1458 := volume h
  have := (floor754 h m).2
  omega

end Ternary.Sunbird
