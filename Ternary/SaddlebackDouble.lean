import Ternary.SaddlebackWeights

/-! The two-line hub and the price of its point-free mark. -/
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

theorem two_set (F : Petrel.Fork L r z) :
    nPair L r 2=0 ∨ nPair L r 2=4 ∨ nPair L r 2=8 := by
  have y : nPair L r 2=Petrel.spoke L r := Kingbird.two_deg L r
  obtain ⟨v,w,u,_,_,_,_,d,_,_,_,t,m,_⟩ := F.lower
  have := F.middle w
  have := F.c; have := halves L r 2
  omega

theorem two_hub (F : Petrel.Fork L r z) : 24≤score L r := by
  have y : nPair L r 2=Petrel.spoke L r := Kingbird.two_deg L r
  have d : 102≤Egret.cost L r := F.lower_row.1
  have := F.b; have := F.c; have := F.two; have := line_cost L r
  have := Egret.lowerCentre F
  have := two_set F
  unfold score S; omega

theorem two_mark (F : Petrel.Fork L r z) (f : Frame L r u a b c t j) :
    34≤score L r+S L r := by
  obtain ⟨v,w,o,α,β,γ,_,d,e,x,y,_,_,_⟩ := F.lower
  have p := minimum_ranks (restrict_double F.double r u) f.minimum
  rw [Harrier.src] at d e
  have vu : v=u := by
    have h : u=v ∨ u=w ∨ u=o := by
      have R : ∀ v w o u : Fin 3, w≠v → o≠v → w≠o → u=v ∨ u=w ∨ u=o := by decide
      exact R v w o u α β γ
    rcases h with h|h|h
    · exact h.symm
    · subst u; omega
    subst u; omega
  subst v
  simp only [Myrtle.first,sumY] at x y
  have := ((Petrel.paid (restrict_double F.double r w) d).1 (by omega)).1
  have := ((Petrel.paid (restrict_double F.double r o) e).1 (by omega)).1
  have k := Egret.bill3 L r α β γ
  simp only [Egret.col,Egret.rows,Myrtle.first,sumY] at k
  have := F.b; have := F.c; have := F.two; have := line_cost L r
  unfold score S; omega

end Ternary.Saddleback
