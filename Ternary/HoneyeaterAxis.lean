import Ternary.BateleurSpectrum

/-! Two marked-axis bounds: 318 and 132. -/
namespace Ternary.Honeyeater
open Lower Chart
set_option maxHeartbeats 2420000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Cut prices expressed entirely in terms of the parent and its paired degrees. -/
def costR (L : List (Box 6)) (i : I) :=
  15*C L 0+14*C L 1+6*C L 2+16*nPair L i 1+22*nPair L i 2+12*nPair L i 3
def costN (L : List (Box 6)) (i : I) :=
  6*C L 0+4*C L 1+3*C L 2+8*nPair L i 1+5*nPair L i 2+6*nPair L i 3

theorem via_faces (L : List (Box 6)) (i : I) :
    costR L i=15*faceSum L i 0+14*faceSum L i 1+6*faceSum L i 2 ∧
    costN L i=6*faceSum L i 0+4*faceSum L i 1+3*faceSum L i 2 := by
  have p₀ : nPair L i 0=0 := by
    have y : nPair L i 0=total L (fun _ => 0) := by
      apply Sora.same
      intro x _
      have g : pairs x=pairs (shrink x i)+bit x i := pairs_shrink x i
      unfold Chough.bar; split <;> omega
    simpa [total_const] using y
  have := halves L i 0; have := halves L i 1; have := halves L i 2
  have t₀ : faceSum L i 0=nGap L i 0+2*nPair L i 1 := Chough.transfer L i 0
  have t₁ : faceSum L i 1=nGap L i 1+2*nPair L i 2 := Chough.transfer L i 1
  have t₂ : faceSum L i 2=nGap L i 2+2*nPair L i 3 := Chough.transfer L i 2
  unfold costR costN
  omega

theorem base (h : Double L) (i : I) : 270≤costR L i ∧ 108≤costN L i :=
  ⟨(via_faces L i).1.symm ▸ (face_low h i).2.1,(Caracara.vertex h i).2⟩

theorem marked (h : Double L) (f : Frame L s u a b c t j) :
    318≤costR L s ∧ 132≤costN L s := by
  have w (v : Letter) : 90≤15*C (restrictList L s v) 0+14*C (restrictList L s v) 1+
    6*C (restrictList L s v) 2 := Hazel.pair_price (by decide) (restrict_double h s v)
  have p (v : Letter) := (Petrel.five (restrict_double h s v)).1
  have := w 0; have := w 1; have := w 2
  have := p 0; have := p 1; have := p 2
  rw [(via_faces L s).1,(via_faces L s).2]
  unfold faceSum
  have z := minimum_ranks (restrict_double h s u) f.minimum
  rcases three_letters u with rfl|rfl|rfl <;> omega

end Ternary.Honeyeater
