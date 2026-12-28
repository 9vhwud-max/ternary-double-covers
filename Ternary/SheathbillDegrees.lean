import Ternary.SheathbillLocal

/-! Sharp bounds on the combined pair and triple degree. -/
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

def Wk (L : List (Box 6)) (i : I) := Petrel.lineSum L Petrel.weak i
def amount (L : List (Box 6)) (i : I) := Petrel.lineSum L tariff5 i
def degree (L : List (Box 6)) (i : I) := nPair L i 2+nPair L i 3

theorem account (L : List (Box 6)) (i : I) :
    amount L i+3*Xi L i=2*C L 2+3*C L 1+4*degree L i ∧
    faceSum L i 1+Xi L i=C L 1+2*nPair L i 2 := by
  have a : amount L i=2*faceSum L i 2+3*faceSum L i 1 := by
    simp only [amount,Petrel.lineSum,sum3,tariff5,faceSum]; omega
  have t₁ : faceSum L i 1=nGap L i 1+2*nPair L i 2 := Chough.transfer L i 1
  have t₂ : faceSum L i 2=nGap L i 2+2*nPair L i 3 := Chough.transfer L i 2
  have := halves L i 1; have := halves L i 2; have := one_deg L i
  unfold degree; omega

theorem local_price (h : Double L) (A : C L 0=0) (B : C L 1=5) (K : C L 2=10)
    (x : Xi L i≤3) : 10+4*many L i≤degree L i+Wk L i := by
  have p (v : Letter) := premium5 (restrict_double h i v)
    (by have := one_cut L i v; omega)
  have w := Quail.vacancies L i
  have a := (account L i).1
  have w₀ := p 0; have w₁ := p 1; have w₂ := p 2
  simp only [many,amount,Wk,minimum5,Petrel.lineSum,sum3] at w a w₀ w₁ w₂ ⊢
  omega

theorem blank_price (h : Double L) (A : C L 0=0) (B : C L 1=5) (K : C L 2=10)
    (x : Xi L i=0) :
    10+4*many L i≤degree L i ∧ (degree L i=10+4*many L i → nPair L i 2=2) := by
  have p (v : Letter) := free_price (restrict_double h i v)
    (by have := one_cut L i v; omega)
  have a := account L i
  have w₀ := p 0; have w₁ := p 1; have w₂ := p 2
  have g := (Caracara.vertex h i).1
  rw [one_deg] at g
  simp only [many,amount,minimum5,Petrel.lineSum,sum3,faceSum] at a w₀ w₁ w₂ ⊢
  omega

end Ternary.Sheathbill
