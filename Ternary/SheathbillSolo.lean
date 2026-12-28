import Ternary.SheathbillDegrees

/-! The five-line hub has degree at least six and cannot carry the mark. -/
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

theorem no_weak (A : C L 0=0) (x : Xi L i=0) : Wk L i=0 := by
  have p (v : Letter) : Petrel.weak (restrictList L i v)=0 := by
    have := one_cut L i v
    have : C (restrictList L i v) 0=0 := by omega
    simp [Petrel.weak,this]
  simp [Wk,Petrel.lineSum,sum3,p]

theorem full_hub (h : Double L) (A : C L 0=0) (B : C L 1=5) (K : C L 2=10)
    (x : Xi L i=5) : 6≤degree L i ∧ many L i=0 := by
  have z (j : I) (ji : j≠i) : Xi L j=0 := by
    have w := Sora.sum_two_le (Xi L) ji
    rw [sum_Xi] at w; omega
  have p (v : Letter) :
      (C (restrictList L i v) 0=2 ∧ 22≤tariff5 (restrictList L i v)) ∨
      (C (restrictList L i v) 0=4 ∧ 11≤tariff5 (restrictList L i v)) ∨
      C (restrictList L i v) 0=0 := by
    have r := restrict_double h i v
    have := one_cut L i v; have := vol5 r
    have := Petrel.solo_weak h A B K x z v
    by_cases e : C (restrictList L i v) 0=2
    · have := two_price r e; omega
    by_cases f : C (restrictList L i v) 0=4
    · have := four_price r f; omega
    omega
  have w := Quail.vacancies L i
  have a := (account L i).1
  have := p 0; have := p 1; have := p 2
  simp only [amount,Petrel.lineSum,sum3] at a w
  have m (v : Letter) (q : (restrictList L i v).length=41) : False := by
    have e : C (restrictList L i v) 0=0 := (minimum_ranks (restrict_double h i v) q).1
    rcases three_letters v with rfl|rfl|rfl <;> omega
  constructor
  · omega
  simp [many]
  exact ⟨⟨m 0,m 1⟩,m 2⟩

end Ternary.Sheathbill
