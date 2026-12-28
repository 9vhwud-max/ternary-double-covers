import Ternary.PotooBudget

/-! The two-point, two-line profile misses the budget by at least 24. -/
namespace Ternary.Potoo
open Lower Chart
set_option maxHeartbeats 2430000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem minimum_fine (h : Double L) (A : C L 0=2) (B : C L 1=2) (K : C L 2=9)
    (i : I) : 48≤fine L i+24*Xi L i := by
  have z := Honeyeater.base h i
  have q := balance L i
  rw [A,B] at q
  unfold fine
  by_cases y : nPair L i 2=3
  · have t : costN L i=62+8*Xi L i+6*nPair L i 3 := by
      unfold costN; rw [one_deg,A,B,K,y]; omega
    by_cases a : Xi L i=0
    · omega
    by_cases b : Xi L i=1 <;> omega
  omega

theorem reject_two (h : Double L) (m : L.length=78) (A : C L 0=2) (B : C L 1=2)
    (K : C L 2=9) : False := by
  obtain ⟨s,u,a,b,c,t,j,f⟩ := Bateleur.have_frame h m
  have := minimum_fine h A B K a; have := minimum_fine h A B K b
  have := minimum_fine h A B K c
  have := (readout L (reorder f.sep)).2.2
  have := pay h m f
  omega

end Ternary.Potoo
