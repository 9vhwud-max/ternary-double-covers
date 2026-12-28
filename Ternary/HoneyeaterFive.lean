import Ternary.HoneyeaterLists

/-! Determine all seven ranks in each of the remaining cases. -/
namespace Ternary.Honeyeater
open Lower Chart
set_option maxHeartbeats 2420000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem accounts (h : Double L) (m : L.length=78) :
    49*C L 0+34*C L 1+20*C L 2+8*C L 3+16*C L 6=610 ∧
    17*C L 0+10*C L 1+4*C L 2+8*C L 5+32*C L 6=410 ∧
    7≤C L 6 := by
  obtain ⟨s,u,a,b,c,t,j,f⟩ := Bateleur.have_frame h m
  have := Caracara.weight h m f.sep
  have := (Bateleur.unique h m).2
  have p := Chough.identity h
  unfold Chough.account at p
  omega

theorem masks (h : Double L) (m : L.length=78) :
    526+112*C L 6≤235*C L 0+254*C L 1+60*C L 2 ∧
    12*C L 6+3*C L 0+2*C L 1≤102 := by
  have := accounts h m
  have := size6 L
  have := Egret.charge h
  have := Tanager.star6 h
  omega

theorem five_lists (h : Double L) (m : L.length=78) :
    five (C L 0) (C L 1) (C L 2) (C L 3) (C L 4) (C L 5) (C L 6) := by
  have := accounts h m
  have := size6 L
  have := masks h m
  rcases low h m with ⟨x,y,z|z⟩|⟨x,y,z⟩|⟨x,y,z|z⟩|⟨x,y,z⟩
  · exact Or.inl ⟨x,y,z,by omega⟩
  · exact Or.inr (Or.inl ⟨x,y,z,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x,y,z,by omega⟩))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x,y,z,by omega⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x,y,z,by omega⟩)))

end Ternary.Honeyeater
