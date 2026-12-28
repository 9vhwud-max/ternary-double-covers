import Ternary.PotooThree

/-! Integer premium for a cut containing two points. -/
namespace Ternary.Jacamar
open Lower Chart
set_option maxHeartbeats 2440000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- A cut containing two points pays a strictly larger integral price. -/
theorem plus_four {D : List (Box 5)} (h : Double D) (a : C D 0=2) (b : C D 1≤5) :
    40≤6*C D 0+4*C D 1+3*C D 2 := by
  have v := vol5 h
  rcases (show C D 1=0 ∨ C D 1=2 ∨ C D 1=4 by omega) with x|x|x
  · have := Hazel.pair_price (by decide) h; omega
  · have := Avocet.two_two h a x; omega
  have := Avocet.two_four (by decide) h a x; omega

theorem cut_rate {D : List (Box 5)} (h : Double D) (a : C D 0≤2) (b : C D 1≤5) :
    36+24*(if D.length=41 then 1 else 0)+2*C D 0≤6*C D 0+4*C D 1+3*C D 2 := by
  split
  · rename_i m; have := minimum_ranks h m; omega
  have := (Petrel.five h).1
  by_cases x : C D 0=2
  · have := plus_four h x b; omega
  have := vol5 h; omega

end Ternary.Jacamar
