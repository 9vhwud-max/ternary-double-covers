import Ternary.CaracaraAlone

/-! No six-dimensional size-78 cover has no points and three lines. -/
namespace Ternary.Caracara
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem upper15 (h : Double L) (m : L.length=78)
    (A : C L 0=0) (B : C L 1=3) : C L 2≤15 := by
  rcases remaining_marks h m with r|⟨z,_⟩
  · exact lone_bound h m r.2 A B
  have := twin_bound h m z
  have := vol6 h
  omega

/-- No hypothesis on any of the five remaining ranks. -/
theorem no_three (h : Double L) (m : L.length=78) (A : C L 0=0) :
    C L 1≠3 := by
  intro B
  have := upper15 h m A B
  have := edge17 h m A B
  omega

theorem lower (h : Double L) (A : C L 0=0) (B : C L 1=3) : 79≤L.length := by
  have := Umber.lower6 h
  by_cases m : L.length=78
  · exact (no_three h m A B).elim
  omega

end Ternary.Caracara
