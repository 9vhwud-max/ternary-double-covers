import Ternary.PrionbirdBounds

/-! Determine the rank histogram and all six widths. -/
namespace Ternary.Prionbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem Hinge.endpoints (D : Hinge) (m : D.L.length=78) :
    Chough.account D.L=797 ∧ Skylark.W D.L=754 ∧ C D.L 5=15 ∧ C D.L 6=7 := by
  have := D.first m
  have := D.second m
  have := D.high m
  have := (floor754 D.cov m).1
  have p := (Chough.limit D.cov).1
  unfold Chough.account at p ⊢
  omega

theorem Hinge.histogram (D : Hinge) (m : D.L.length=78) :
    C D.L 0=0 ∧ C D.L 1=3 ∧ C D.L 2=11 ∧ C D.L 3=24 ∧
    C D.L 4=18 ∧ C D.L 5=15 ∧ C D.L 6=7 := by
  obtain ⟨p,_,_,_⟩ := D.endpoints m
  have := D.endpoints m
  obtain ⟨a,b,c⟩ := (Chough.limit D.cov).2 (by omega)
  have := size6 D.L
  have := vol6 D.cov
  omega

theorem Hinge.widths (D : Hinge) (m : D.L.length=78) :
    depth D.L D.s=125 ∧ depth D.L D.a=125 ∧
    depth D.L D.t=126 ∧ depth D.L D.j=126 ∧ depth D.L D.b=126 ∧ depth D.L D.c=126 := by
  have := D.off m
  have := D.endpoints m
  have := Chough.widths D.order D.L
  have := depth_floor D.cov m D.s
  have := depth_floor D.cov m D.a
  omega

end Ternary.Prionbird
