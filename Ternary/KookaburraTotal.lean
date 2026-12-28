import Ternary.KookaburraAcross

/-! Sum the support identities and count fifteen actual front tiles. -/
namespace Ternary.Kookaburra
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def scaleR (L : List (Box 6)) (a b c : I) :=
  18*C L 0+12*C L 1+9*C L 2+
    8*Caracara.band L a b c 1+5*Caracara.band L a b c 2+6*Caracara.band L a b c 3
def price (L : List (Box 6)) :=
  49*C L 0+34*C L 1+20*C L 2+8*C L 3
def tally (L : List (Box 6)) (a b c : I) (F : Nat → Nat → Nat) :=
  total L (fun x => F (pairs x) (bit x a+bit x b+bit x c))

theorem first_id (L : List (Box 6)) (z : Six s t j a b c) :
    4*(centreCost L a+centreCost L b+centreCost L c)+5*mix9 L s t j a b c+
      176*tally L a b c tile+tally L a b c hot1=22*price L := by
  simp only [centreCost,mix9,cutPL,tally,price,C,←total_scale,←total_plus]
  apply Sora.same; intro x _
  have h (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  rw [z.mass x]
  exact (bills ⟨_,h s⟩ ⟨_,h t⟩ ⟨_,h j⟩ ⟨_,h a⟩ ⟨_,h b⟩ ⟨_,h c⟩).1

theorem next_id (L : List (Box 6)) (z : Six s t j a b c) :
    centreCost L a+centreCost L b+centreCost L c+10*scaleR L a b c+
      216*tally L a b c tile+144*tally L a b c (shelf 1)+72*tally L a b c (shelf 2)+
      tally L a b c hot2=27*price L := by
  simp only [centreCost,scaleR,Caracara.band,nPair,Chough.bar,tally,price,C,←total_scale,←total_plus]
  apply Sora.same; intro x _
  have h (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  rw [z.mass x]
  exact (bills ⟨_,h s⟩ ⟨_,h t⟩ ⟨_,h j⟩ ⟨_,h a⟩ ⟨_,h b⟩ ⟨_,h c⟩).2

theorem tiles (h : Double L) (m : L.length=78)
    (f : Frame L s u a b c t j) (g : Frame L t v d e i s j) :
    15≤tally L a b c tile := by
  have z := reorder f.sep
  have y := fronts h m f g
  rw [←edge_eq L z.2.1,←edge_eq L z.2.2.2.2.2.1] at y
  refine Nat.le_trans y ?_
  simp only [tally,Thornbill.edge,Kingbird.tri,←total_plus]
  apply total_le; intro x _
  have := Kestrel.bits x s; have := Kestrel.bits x t; have := Kestrel.bits x j
  simp only [bothAt,Kingbird.pin,tile,z.mass x]
  split <;> split <;> split <;> split <;> omega

end Ternary.Kookaburra
