import Ternary.CaracaraTwins

/-! The last single-plane stratum fails on the bridge cuts. -/
namespace Ternary.Caracara
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem large_slope (h : Double L) (A : C L 0=0) (B : C L 1=3)
    (f : Frame L s u a b c t j) (p : 5≤Xij L t j) :
    1348+26*Xij L t j≤80*C L 2+24*C L 3 := by
  obtain ⟨x,y,r⟩ := star h A B
  obtain ⟨o,H⟩ := Sora.getHub h A B y r
  obtain ⟨F,G⟩ := Wagtail.routing H
  obtain ⟨_,_,_,st,sj,_,_,_,_,_,_,_,_,_,tj,_⟩ := f.sep
  have D : Sora.Distinct s t j := ⟨st,sj,tj⟩
  have := front_account (by decide) H G D
  have := cap24 H s t j
  have := multiple_room (by decide) (by decide) H G tj
  have := rate_large L D p
  have := lifted f
  omega

theorem lone_bound (h : Double L) (m : L.length=78) (w : Skylark.W L=755)
    (A : C L 0=0) (B : C L 1=3) : C L 2≤15 := by
  obtain ⟨s,u,a,b,c,t,j,f⟩ := exists_frame h m
  have p : 12≤Xij L t j+tri L s t j := lifted f
  have x := weight h m f.sep
  have g := capacity L (reorder f.sep)
  have y := demand h (reorder f.sep)
  have n := (vertex h s).1
  have d := vol6 h
  have l : C L 2≤15 ∨ (C L 2=17 ∧ C L 3≤7) := by omega
  rcases l with q|q
  · exact q
  have r : Xij L t j≤6 := by
    by_cases z : 5≤Xij L t j
    · have := large_slope h A B f z
      omega
    omega
  have a₀ : nPair L s 1=0 ∧ nPair L s 2=3 ∧ bridges L s a b c 3=0 := by omega
  omega

end Ternary.Caracara
