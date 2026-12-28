import Ternary.BataraUnique

/-! Four of the six squares, and four masks in each row, survive any rear letter. -/
namespace Ternary.Megapode
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- A rear letter belongs to four of the six squares. -/
theorem square_four (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l : Letter) :
    cutFee L a l (panel s t j u)=4 := by
  have p : ∀ x∈L, panel s t j u x≠0 → bit x a=1 := by
    intro x _ y
    exact (all_back e (panel_info y).2.2.2.1).1
  have := pair_account p l
  have := panel_two h d e l
  have := panel_six d
  omega

/-- The same holds for the six masks in each row. -/
theorem row_four (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l v : Letter) :
    cutFee L a l (Tinamou.chosen s t j u v)=4 := by
  have p : ∀ x∈L, Tinamou.chosen s t j u v x≠0 → bit x a=1 := by
    intro x _ y
    by_cases m : Spread s t j u v x
    · exact (all_back e m.2.2.2).1
    simp [Tinamou.chosen,m] at y
  have := pair_account p l
  have := pair_two h d e v l
  have := row_six h d e v
  omega

end Ternary.Megapode
