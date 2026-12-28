import Ternary.HoneyeaterPayments

/-! Spend the twelve J pairs and retain the cost of extra front edges. -/
namespace Ternary.Honeyeater
open Lower Chart
set_option maxHeartbeats 2420000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem shadows (L : List (Box 6)) (s t j : I) :
    tri L s t j≤Thornbill.edge L t j 3 ∧
    tri L s t j≤Thornbill.edge L s t 3 ∧
    tri L s t j≤Thornbill.edge L s j 3 := by
  refine ⟨?_,?_,?_⟩ <;> apply total_le <;> intro x _ <;>
    unfold Kingbird.pin bothAt <;> split <;> split <;> omega

theorem requirements (f : Frame L s u a b c t j) :
    12≤Xij L t j+tri L s t j ∧
    2*Xij L t j+Xij L s t+Xij L s j≤nPair L t 2+nPair L j 2 ∧
    tri L s t j≤Thornbill.edge L t j 3 ∧
    2*tri L s t j≤Thornbill.edge L s t 3+Thornbill.edge L s j 3 := by
  have z := Bateleur.front_rows L (reorder f.sep)
  rw [Kingbird.two_deg,Kingbird.two_deg]
  unfold Zinc.deg
  have := shadows L s t j
  exact ⟨Wattlebird.lifted f,by omega,by omega,by omega⟩

theorem reserve (f : Frame L s u a b c t j) :
    3456+156*(Xi L t+Xi L j)+72*Xi L s+144*(Xij L s t+Xij L s j)≤frontBill L s t j ∧
    1728+120*(Xi L t+Xi L j)≤otherBill L t j := by
  have := requirements f
  unfold frontBill otherBill
  omega

theorem both_caps (h : Double L) (m : L.length=78) :
    305*C L 0+154*C L 1+48*C L 2≤1362 ∧
    305*C L 0+166*C L 1+60*C L 2≤1542 := by
  obtain ⟨s,u,a,b,c,t,j,f⟩ := Bateleur.have_frame h m
  have := allowance h m f
  have := reserve f
  have := seven_masks h m f.sep
  omega

end Ternary.Honeyeater
