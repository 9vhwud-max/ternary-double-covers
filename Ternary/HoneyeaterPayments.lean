import Ternary.HoneyeaterPrices

/-! Pay for both decompositions on the same occurrences. -/
namespace Ternary.Honeyeater
open Lower Chart
set_option maxHeartbeats 2420000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem payments (L : List (Box 6)) (z : Six s t j a b c) :
    5*(costR L a+costR L b+costR L c)+11*costR L s+
      14*(costN L a+costN L b+costN L c)+2*costN L s+9*weave L t j a b c+
      frontBill L s t j+1830*C L 0+924*C L 1+288*C L 2=54*Kookaburra.price L ∧
    2*(costR L a+costR L b+costR L c)+2*costR L s+
      20*(costN L a+costN L b+costN L c)+20*costN L s+9*weave L t j a b c+
      9*(cutPL L s t+cutPL L s j)+otherBill L t j+
      1830*C L 0+996*C L 1+360*C L 2=54*Kookaburra.price L := by
  have u (x : Box 6) (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  obtain ⟨st,sj,_,_,_,tj,_⟩ := id z
  unfold frontBill otherBill
  simp only [←one_deg,←Kingbird.edge_eq L st,←Kingbird.edge_eq L sj,←Kingbird.edge_eq L tj]
  constructor <;>
    simp only [costR,costN,weave,Kookaburra.along,cutPL,Kookaburra.price,C,
      nPair,Thornbill.edge,←total_scale,←total_plus] <;>
    apply Sora.same <;> intro x _ <;> simp only [Chough.bar,bothAt,z.mass x] <;>
    have p := prices64 ⟨_,u x s⟩ ⟨_,u x t⟩ ⟨_,u x j⟩ ⟨_,u x a⟩ ⟨_,u x b⟩ ⟨_,u x c⟩
  · exact p.1
  exact p.2

theorem allowance (h : Double L) (m : L.length=78)
    (f : Frame L s u a b c t j) :
    1830*C L 0+924*C L 1+288*C L 2+frontBill L s t j+864*C L 6≤17676 ∧
    1830*C L 0+996*C L 1+360*C L 2+otherBill L t j+864*C L 6≤17028 := by
  have z := reorder f.sep
  have w : Kookaburra.price L+16*C L 6=610 := by
    have := (Bateleur.unique h m).2
    have := Caracara.weight h m z
    unfold Kookaburra.price; omega
  have := base h a; have := base h b; have := base h c
  have := marked h f; have := weave324 h z
  have := cut90 h f; have := cut90 h f.ij
  have := payments L z
  omega

end Ternary.Honeyeater
