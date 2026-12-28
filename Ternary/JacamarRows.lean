import Ternary.JacamarTriples

/-! Spend each of the six two-cut prices on actual crossings. -/
namespace Ternary.Jacamar
open Lower Chart
set_option maxHeartbeats 2440000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem cross_price (h : Double L) (A : C L 0=2) (B : C L 1=0) (x : i≠j) :
    12≤nPair L i 2+nPair L j 2+Xij L i j+2*Thornbill.edge L i j 3 := by
  have w := Caracara.two_cuts h x
  rw [Kingbird.edge_eq L x,empty_lines B,empty_lines B] at w; omega

def frontE (L : List (Box 6)) (t j : I) := nPair L t 2+nPair L j 2

theorem rows (L : List (Box 6)) (z : Six s t j a b c) :
    nPair L t 2=Xij L s t+Xij L t j+span L t a b c ∧
    nPair L j 2=Xij L s j+Xij L t j+span L j a b c := by
  rw [Kingbird.two_deg,Kingbird.two_deg]; exact (Bateleur.front_rows L z).2

theorem crossing (h : Double L) (A : C L 0=2) (B : C L 1=0) (z : Six s t j a b c) :
    72+2*Xij L t j≤4*frontE L t j+2*band L a b c 2+2*crosses L t j a b c := by
  have w := rows L z
  obtain ⟨_,_,_,_,_,_,ta,tb,tc,ja,jb,jc,_⟩ := z
  have := cross_price h A B ta; have := cross_price h A B tb; have := cross_price h A B tc
  have := cross_price h A B ja; have := cross_price h A B jb; have := cross_price h A B jc
  unfold Cockatiel.span at w
  unfold Caracara.band crosses bridges frontE; omega

end Ternary.Jacamar
