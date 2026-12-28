import Ternary.JacamarParity

/-! The scores on blanks and the three-line hub. -/
namespace Ternary.Saddleback
open Lower Chart
set_option maxHeartbeats 2450000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo Jacamar
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

variable {r z : I}

def S (L : List (Box 6)) (i : I) := Xi L i+nPair L i 2
def score (L : List (Box 6)) (i : I) := 2*nPair L i 3+S L i

theorem line_cost (L : List (Box 6)) (i : I) :
    Egret.cost L i+4*Xi L i=4*C L 1+3*C L 2+5*nPair L i 2+6*nPair L i 3 := by
  have a : Egret.cost L i=3*faceSum L i 2+4*faceSum L i 1 := by
    simp only [Egret.cost,Petrel.lineSum,sum3,Petrel.price,faceSum]; omega
  have t₁ : faceSum L i 1=nGap L i 1+2*nPair L i 2 := Chough.transfer L i 1
  have t₂ : faceSum L i 2=nGap L i 2+2*nPair L i 3 := Chough.transfer L i 2
  have := halves L i 1; have := halves L i 2; have := one_deg L i
  omega

theorem blank (F : Petrel.Fork L r z) (x : Xi L i=0) : nPair L i 2=2 ∨ nPair L i 2=4 := by
  rw [Kingbird.two_deg]
  unfold Zinc.deg
  have := F.classes x; have := degree_four F x; omega

theorem three_hub (F : Petrel.Fork L r z) : nPair L z 2=0 ∧ 25≤score L z := by
  have y : nPair L z 2=0 := by
    have p (i : I) : Xij L z i=0 := by
      rw [Xij_symm]
      by_cases a : i=r
      · subst i; exact F.zero
      by_cases b : i=z
      · simp [Xij,b]
      exact (F.classes (F.blank i a b)).1
    rw [Kingbird.two_deg]
    simp [Zinc.deg,sumI,p]
  have d : 98≤Egret.cost L z := F.upper_row.1
  have := F.b; have := F.c; have := F.three; have := line_cost L z
  unfold score S; omega

end Ternary.Saddleback
