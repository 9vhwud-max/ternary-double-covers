import Ternary.SwiftletCentre

/-! The three surviving normal forms have identical centres. -/
namespace Ternary.Swiftlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Motacilla
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}

variable {δ₀ : Bool}
theorem coincident (h : Double L) (m : L.length=78) (x : 2≤many L s) :
    Pattern false .T L s ∨ Pattern false .A L s ∨ Pattern false .C L s := by
  rcases six_cases h m x with (⟨D,_,_,p⟩ | ⟨D,_,_,p⟩ | ⟨D,_,_,p⟩) | out
  · exact False.elim (reject_1t D p)
  · exact False.elim (reject_1b D p)
  · exact False.elim (reject_1c D p)
  exact out

end Ternary.Swiftlet
