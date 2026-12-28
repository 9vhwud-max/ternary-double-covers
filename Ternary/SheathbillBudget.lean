import Ternary.SheathbillSolo

/-! Retain every crossing fee and double-count no front edge. -/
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

def D (L : List (Box 6)) (s a b c : I) :=
  degree L s+degree L a+degree L b+degree L c

def U (L : List (Box 6)) (t j : I) := nPair L t 2+nPair L j 2-2*Xij L t j

theorem at_least_two (h : Double L) (A : C L 0=0) (B : C L 1=5) (i : I) : 2≤Saddleback.S L i := by
  have w := (Caracara.vertex h i).1
  rw [one_deg] at w; unfold Saddleback.S; omega

theorem s_mark (f : Frame L s u a b c t j) : 1≤many L s := by
  have m : (restrictList L s u).length=41 := f.minimum
  unfold many
  rcases three_letters u with rfl|rfl|rfl <;> rw [ite_eq_left m] <;> omega

theorem balance (L : List (Box 6)) (p : Six s t j a b c)
    (B : C L 1=5) (K : C L 2=10) :
    Saddleback.S L s+Saddleback.S L a+Saddleback.S L b+Saddleback.S L c+Saddleback.S L t+Saddleback.S L j=25 ∧
    nPair L t 2+nPair L j 2=2*Xij L t j+U L t j := by
  have l := (Cockatiel.readout L p).2.2
  have := Jacamar.rows L p
  have := Kingbird.pair_sum L p
  unfold Cockatiel.head at l
  unfold Saddleback.S U; omega

theorem combined (f : Frame L s u a b c t j)
    (B : C L 1=5) (K : C L 2=10) (T : C L 3=16) :
    sixFees L t j a b c+4*D L s a b c+2*U L t j+2*Saddleback.S L s≤
      226+2*Xij L t j+Xi L t+Xi L j := by
  have p := reorder f.sep
  have v := Saddleback.high f
  have w := balance L p B K
  have l := (Cockatiel.readout L p).2.2
  unfold Cockatiel.head at l
  unfold Saddleback.totalBill Saddleback.score at v
  unfold D degree
  unfold Saddleback.S at v w ⊢
  omega

theorem costs (h : Double L) (A : C L 0=0) (B : C L 1=5)
    (K : C L 2=10) (T : C L 3=16) (f : Frame L s u a b c t j) :
    4*D L s a b c+2*U L t j≤156+2*Xij L t j+Xi L t+Xi L j := by
  have := combined f B K T
  have := (sixty_six h A B (reorder f.sep)).1; have := at_least_two h A B s
  omega

end Ternary.Sheathbill
