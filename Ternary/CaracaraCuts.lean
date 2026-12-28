import Ternary.BellminerSeventeen

/-! The rear demand of three axes and their three crossing cuts. -/
namespace Ternary.Caracara
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- No size or profile assumption. -/
theorem vertex (h : Double L) (i : I) :
    18≤3*C L 0+2*C L 1+4*nPair L i 1+4*nPair L i 2 ∧
    108≤6*C L 0+4*C L 1+3*C L 2+8*nPair L i 1+5*nPair L i 2+6*nPair L i 3 := by
  have p (v : Letter) := (Petrel.five (restrict_double h i v)).1
  have g : 108≤6*faceSum L i 0+4*faceSum L i 1+3*faceSum L i 2 := by
    have := p 0; have := p 1; have := p 2
    unfold faceSum; omega
  have := (face_low h i).1
  have := halves L i 0; have := halves L i 1; have := halves L i 2
  have t₀ : faceSum L i 0=nGap L i 0+2*nPair L i 1 := Chough.transfer L i 0
  have t₁ : faceSum L i 1=nGap L i 1+2*nPair L i 2 := Chough.transfer L i 1
  have t₂ : faceSum L i 2=nGap L i 2+2*nPair L i 3 := Chough.transfer L i 2
  omega

theorem two_cuts (h : Double L) (l : i≠j) :
    54≤3*C L 0+2*C L 1+4*(nPair L i 1+nPair L j 1+nPair L i 2+nPair L j 2+
        Thornbill.edge L i j 2+2*Thornbill.edge L i j 3) := by
  refine Nat.le_trans (Groundjay.two_axes h l) (Nat.le_of_eq ?_)
  simp only [C,cutPL,nPair,Thornbill.edge,← total_scale,← total_plus]
  exact Sora.same (fun x _ => row_cross x l)

def band (L : List (Box 6)) (a b c : I) (r : Nat) :=
  nPair L a r+nPair L b r+nPair L c r

def bridges (L : List (Box 6)) (s a b c : I) (r : Nat) :=
  Thornbill.edge L s a r+Thornbill.edge L s b r+Thornbill.edge L s c r

theorem demand (h : Double L) (z : Six s t j a b c) :
    324≤18*C L 0+12*C L 1+9*C L 2+
      8*band L a b c 1+5*band L a b c 2+6*band L a b c 3 ∧
    162≤9*C L 0+6*C L 1+4*(3*nPair L s 1+band L a b c 1+
      3*nPair L s 2+band L a b c 2+bridges L s a b c 2+2*bridges L s a b c 3) := by
  obtain ⟨st,sj,sa,sb,sc,_⟩ := z
  have := (vertex h a).2; have := (vertex h b).2; have := (vertex h c).2
  have := two_cuts h sa; have := two_cuts h sb; have := two_cuts h sc
  unfold band bridges
  omega

end Ternary.Caracara
