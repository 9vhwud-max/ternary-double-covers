import Ternary.JacamarRows

/-! Only a single positive edge can touch the two J axes. -/
namespace Ternary.Jacamar
open Lower Chart
set_option maxHeartbeats 2440000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem off_front (h : Double L) (A : C L 0=2) (B : C L 1=0) (K : C L 2=14)
    (f : Frame L s u a b c t j) :
    156≤3*(nPair L s 3+Caracara.band L a b c 3)+4*(nPair L s 2+Caracara.band L a b c 2) := by
  have := (at_mark h A B K f).2.1
  have := (each h A B K a).2.1; have := (each h A B K b).2.1; have := (each h A B K c).2.1
  unfold Caracara.band; omega

theorem bill (h : Double L) (A : C L 0=2) (B : C L 1=0) (K : C L 2=14)
    (T : C L 3=15) (f : Frame L s u a b c t j) :
    5*frontE L t j+3*nPair L s 2≤14+9*Xij L t j := by
  have z := reorder f.sep
  have w : nPair L s 2+frontE L t j+Caracara.band L a b c 2=28 := by
    have := Kingbird.pair_sum L z; unfold frontE Caracara.band; omega
  have := (Honeyeater.requirements f).1
  have := off_front h A B K f
  have := crossing h A B z
  have := triple_cap L z
  omega

theorem separated (h : Double L) (A : C L 0=2) (B : C L 1=0) (K : C L 2=14)
    (T : C L 3=15) (f : Frame L s u a b c t j) :
    nPair L s 2=3 ∧ 3≤Xij L t j ∧ Xij L t j≤5 ∧
      nPair L t 2=Xij L t j ∧ nPair L j 2=Xij L t j ∧
      span L t a b c=0 ∧ span L j a b c=0 := by
  have := (each h A B K s).1; have := (each h A B K t).1; have := (each h A B K j).1
  have := rows L (reorder f.sep)
  have w := bill h A B K T f
  unfold frontE at w; omega

end Ternary.Jacamar
