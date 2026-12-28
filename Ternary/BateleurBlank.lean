import Ternary.BateleurPartners

/-! The remaining front direction cannot be blank. -/
namespace Ternary.Bateleur
open Lower Chart
set_option maxHeartbeats 2410000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem front_rows (L : List (Box 6)) (z : Six s t j a b c) :
    sumI (Xij L s)=Xij L s t+Xij L s j+span L s a b c ∧
    sumI (Xij L t)=Xij L s t+Xij L t j+span L t a b c ∧
    sumI (Xij L j)=Xij L s j+Xij L t j+span L j a b c := by
  have diag (i : I) : Xij L i i=0 := by simp [Xij]
  rw [z.sum,z.sum,z.sum,diag,diag,diag,Xij_symm L t s,Xij_symm L j s,Xij_symm L j t]
  unfold span; omega

theorem not_blank (h : Double L) (m : L.length=78) (z : sumI (many L)=2)
    (f : Frame L s u a b c t j) (g : Frame L t v d e i s j)
    (F : Petrel.Fork L k₀ v₀) : Xi L j≠0 := by
  intro y
  have A := F.a; have B := F.b
  have p := reorder f.sep
  have l := (readout L p).2.2
  have e := (median h A f g y).1
  have w := corridor h m f g
  have q := tickets h m z f g
  have n : head L s t j≠1 := by
    have := Xi_no_one h A s; have := Xi_no_one h A t
    unfold head; omega
  have r : head L s t j=0 := by omega
  have a₀ : Xi L s=0 := by unfold head at r; omega
  have b₀ : Xi L t=0 := by unfold head at r; omega
  have := degree_four F y
  have := (front_rows L p).2.2
  have w₀ := left_bridge h A f g a₀ y (by omega)
  have w₁ := right_bridge h A f g b₀ y (by omega)
  omega

end Ternary.Bateleur
