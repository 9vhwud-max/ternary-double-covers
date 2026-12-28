import Ternary.KookaburraFive

/-! One dual inequality involving all three prices. -/
namespace Ternary.Cockatiel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def advance (k r : Nat) :=
  762*tag 1 k+216*tag 2 k+372*(if k=1 ∧ r=0 then 1 else 0)
set_option synthInstance.maxSize 8192 in
theorem slots : ∀ S T J A B C : Fin 2,
    let r := A.val+B.val+C.val
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    let R := rearFee k A+rearFee k B+rearFee k C
    let M := middle S T J A k+middle S T J B k+middle S T J C k
    8*R+8*lowR A B C k+9*M+432*tile k r+180*shelf 1 k r+advance k r ≤
       54*value k := by decide +kernel

theorem blend (L : List (Box 6)) (z : Six s t j a b c) :
    8*(centreCost L a+centreCost L b+centreCost L c)+8*scaleR L a b c+
      9*mix9 L s t j a b c+432*Kookaburra.tally L a b c tile+180*Kookaburra.tally L a b c (shelf 1)+
      Kookaburra.tally L a b c advance ≤54*Kookaburra.price L := by
  simp only [centreCost,scaleR,Caracara.band,nPair,Chough.bar,mix9,cutPL,
    Kookaburra.tally,Kookaburra.price,C,←total_scale,←total_plus]
  apply total_le; intro x _
  have h (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  rw [z.mass x]
  exact slots ⟨_,h s⟩ ⟨_,h t⟩ ⟨_,h j⟩ ⟨_,h a⟩ ⟨_,h b⟩ ⟨_,h c⟩

end Ternary.Cockatiel
