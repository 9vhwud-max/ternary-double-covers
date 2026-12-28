import Ternary.SaddlebackTen

/-! A price with free equality only at three or fewer lines. -/
namespace Ternary.Sheathbill
open Lower Chart
set_option maxHeartbeats 2460000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo Jacamar Saddleback
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

variable {r z : I}

def tariff5 (D : List (Box 5)) := 2*C D 2+3*C D 1
def minimum5 (D : List (Box 5)) := if D.length=41 then 1 else 0

theorem free_price {D : List (Box 5)} (h : Double D) (x : C D 0=0) :
    25+16*minimum5 D≤tariff5 D ∧
    (tariff5 D=25+16*minimum5 D → C D 1≤3) := by
  have p := (Petrel.free h x).1
  have := vol5 h
  unfold Petrel.price at p
  unfold minimum5 tariff5
  split
  · rename_i m; have := minimum_ranks h m; omega
  omega

theorem two_price {D : List (Box 5)} (h : Double D) (x : C D 0=2) :
    22≤tariff5 D+4*Petrel.weak D := by
  have := vol5 h
  have := Petrel.paid h x
  have := Avocet.two_four (by decide) h x
  unfold tariff5 Petrel.weak
  split <;> omega

theorem four_price {D : List (Box 5)} (h : Double D) (x : C D 0=4) :
    11≤tariff5 D := by
  have p := (Petrel.low_four h x).1
  unfold Petrel.price at p
  have := vol5 h; unfold tariff5; omega

theorem premium5 {D : List (Box 5)} (h : Double D) (x : C D 0≤3) :
    50+32*minimum5 D≤2*tariff5 D+3*C D 0+8*Petrel.weak D := by
  have := vol5 h
  by_cases p : C D 0=0
  · have := free_price h p; omega
  have q := two_price h (by omega)
  unfold minimum5
  split
  · rename_i m; have := minimum_ranks h m; omega
  omega

end Ternary.Sheathbill
