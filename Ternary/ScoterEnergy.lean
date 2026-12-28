import Ternary.ScoterSum

/-! A high pair-side sum is necessary at size 78. -/
namespace Ternary.Scoter
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem top763 (h : Double L) (m : L.length=78) :
    Skylark.W L+C L 6≤763 := by
  have id := Chough.identity h
  unfold Chough.account at id
  have := size6 L
  have := vol6 h
  have := Tanager.star6 h
  have := Hazel.base_price h
  omega

theorem energy_balance (h : Double L) :
    4*energy L+32*L.length+8*C L 6 =
      36*total L pairs+1458+31*C L 0+14*C L 1+4*C L 2 := by
  rw [energy_eq,sum6 L (fun k => k*(k+4)),sum6 L (fun k => k)]
  have := size6 L
  have := vol6 h
  omega

/-- The lower bound is 2318 at width 754 and 2329 at width 755. -/
theorem hot_floor (h : Double L) (m : L.length=78) :
    11*Skylark.W L≤energy L+5976 := by
  have := energy_balance h
  have a := top763 h m
  have p := Hazel.base_price h
  have b : 108≤18*C L 0+14*C L 1+6*C L 2 :=
    Avocet.even_price (by decide) (by decide) h
  unfold Skylark.W at a ⊢
  rw [total_plus,total_const] at a ⊢
  omega

end Ternary.Scoter
