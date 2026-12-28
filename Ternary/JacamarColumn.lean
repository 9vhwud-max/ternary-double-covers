import Ternary.JacamarSeparation

/-! Odd two-cut rounding and a common upper budget. -/
namespace Ternary.Jacamar
open Lower Chart
set_option maxHeartbeats 2440000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def chargeR (L : List (Box 6)) (t j i : I) :=
  2*nPair L i 3+3*nPair L i 2+Thornbill.edge L t i 3+Thornbill.edge L j i 3+Xij L t j

def tariff (p e d : Nat) := 32≤d ∧ (d≤33 → e=6) ∧ (p=5 → 33≤d)

theorem column {p e x y r : Nat} (w : bounds e r 0)
    (a : 12≤p+e+2*x) (b : 12≤p+e+2*y) :
    tariff p e (2*r+3*e+x+y+p) := by
  unfold bounds at w; unfold tariff; omega

theorem charge (h : Double L) (A : C L 0=2) (B : C L 1=0) (K : C L 2=14)
    (ta : t≠i) (ja : j≠i) (pt : nPair L t 2=Xij L t j) (pj : nPair L j 2=Xij L t j)
    (x : Xij L t i=0) (y : Xij L j i=0) :
    tariff (Xij L t j) (nPair L i 2) (chargeR L t j i) := by
  have := cross_price h A B ta; have := cross_price h A B ja
  exact column (each h A B K i) (by omega) (by omega)

theorem budget (h : Double L) (A : C L 0=2) (B : C L 1=0) (K : C L 2=14)
    (T : C L 3=15) (f : Frame L s u a b c t j) :
    chargeR L t j a+chargeR L t j b+chargeR L t j c≤93+Xij L t j := by
  have z := reorder f.sep
  have := (at_mark h A B K f).2.2.1
  have := Kingbird.pair_sum L z
  have := Honeyeater.requirements f
  have w := triple_cap L z
  unfold Caracara.band crosses bridges at w
  unfold chargeR; omega

end Ternary.Jacamar
