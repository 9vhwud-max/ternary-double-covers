import Ternary.HoneyeaterFive

/-! Retain the separate integral surpluses of four axes. -/
namespace Ternary.Potoo
open Lower Chart
set_option maxHeartbeats 2430000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def fine (L : List (Box 6)) (i : I) :=
  5*(costR L i-270)+14*(costN L i-108)
def markFine (L : List (Box 6)) (s : I) :=
  11*(costR L s-318)+2*(costN L s-132)
def bridge (L : List (Box 6)) (t j : I) := nPair L t 2+nPair L j 2-2*Xij L t j
def loss (L : List (Box 6)) (s t j : I) :=
  156*(Xi L t+Xi L j)+72*Xi L s+108*bridge L t j+36*(Xij L s t+Xij L s j)+
  288*(Xij L t j+tri L s t j-12)+144*(Thornbill.edge L t j 3-tri L s t j)+
  72*(Thornbill.edge L s t 3+Thornbill.edge L s j 3-2*tri L s t j)

theorem debit (f : Frame L s u a b c t j) :
    3456+loss L s t j=frontBill L s t j := by
  have := requirements f
  unfold loss bridge frontBill; omega

theorem pay (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j) :
    1830*C L 0+924*C L 1+288*C L 2+fine L a+fine L b+fine L c+
      markFine L s+loss L s t j≤8172 := by
  have x := reorder f.sep
  have v : Kookaburra.price L≤498 := by
    have := Honeyeater.accounts h m
    unfold Kookaburra.price; omega
  have := (payments L x).1
  have := weave324 h x
  have := Honeyeater.base h a; have := Honeyeater.base h b
  have := Honeyeater.base h c; have := marked h f
  have := debit f
  unfold fine markFine
  omega

theorem balance (L : List (Box 6)) (i : I) :
    costR L i=2*costN L i+3*C L 0+6*C L 1+12*nPair L i 2 := by
  unfold costR costN; omega

end Ternary.Potoo
