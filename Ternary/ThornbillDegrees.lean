import Ternary.MesiteLow

/-! Prices at all three letters in terms of the first four degrees. -/
namespace Ternary.Thornbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem face_low (h : Double L) (i : I) :
    18≤3*faceSum L i 0+2*faceSum L i 1 ∧
    270≤15*faceSum L i 0+14*faceSum L i 1+6*faceSum L i 2 ∧
    3366≤99*faceSum L i 0+86*faceSum L i 1+60*faceSum L i 2+24*faceSum L i 3 := by
  have low (v : Letter) :
      90≤15*C (restrictList L i v) 0+14*C (restrictList L i v) 1+
        6*C (restrictList L i v) 2 := Hazel.pair_price (by decide) (restrict_double h i v)
  have := low 0; have := low 1; have := low 2
  have := Hazel.base_price (restrict_double h i 0)
  have := Hazel.base_price (restrict_double h i 1)
  have := Hazel.base_price (restrict_double h i 2)
  have a := Avocet.price (restrict_double h i 0)
  have b := Avocet.price (restrict_double h i 1)
  have c := Avocet.price (restrict_double h i 2)
  unfold Avocet.low at a b c
  unfold faceSum
  omega

theorem basic_degrees (h : Double L) (m : L.length=78) (p : 2≤many L s) (i : I) :
    3≤nPair L i 1+nPair L i 2 ∧
    81≤8*nPair L i 1+11*nPair L i 2+6*nPair L i 3 ∧
    3366≤1446+112*nPair L i 1+112*nPair L i 2+96*nPair L i 3+48*nPair L i 4 := by
  obtain ⟨a,b,c,d,_⟩ := ranks78 h m p
  obtain ⟨x,y,z⟩ := face_low h i
  have := halves L i 0; have := halves L i 1
  have := halves L i 2; have := halves L i 3
  have t₀ : faceSum L i 0=nGap L i 0+2*nPair L i 1 := Chough.transfer L i 0
  have t₁ : faceSum L i 1=nGap L i 1+2*nPair L i 2 := Chough.transfer L i 1
  have t₂ : faceSum L i 2=nGap L i 2+2*nPair L i 3 := Chough.transfer L i 2
  have t₃ : faceSum L i 3=nGap L i 3+2*nPair L i 4 := Chough.transfer L i 3
  omega

end Ternary.Thornbill
