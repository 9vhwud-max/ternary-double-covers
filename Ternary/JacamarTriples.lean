import Ternary.JacamarPremium

/-! Retain all six crossings and the marked lift. -/
namespace Ternary.Jacamar
open Lower Chart
set_option maxHeartbeats 2440000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

set_option synthInstance.maxSize 8192 in
/-- Pay the rear crossings and the distinguished triple from the same supports. -/
theorem flags : ∀ (S T J A B C : Fin 2),
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    let p (r : Nat) := mark2 3 r A k+mark2 3 r B k+mark2 3 r C k
    let q := if k=3 ∧ S.val=1 ∧ T.val=1 ∧ J.val=1 then 1 else 0
    2*(has 3 S k+(has 3 A k+has 3 B k+has 3 C k))+
      (p T+p J)+4*q≤6*(if k=3 then 1 else 0) := by decide +kernel

def crosses (L : List (Box 6)) (t j a b c : I) :=
  bridges L t a b c 3+bridges L j a b c 3

theorem triple_cap (L : List (Box 6)) (z : Six s t j a b c) :
    2*(nPair L s 3+band L a b c 3)+crosses L t j a b c+4*tri L s t j≤6*C L 3 := by
  have u (x : Box 6) (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  simp only [Kingbird.tri,Caracara.band,crosses,bridges,Thornbill.edge,nPair,C,←total_scale,←total_plus]
  apply total_le
  intro x _
  simp only [Kingbird.pin,bothAt,Chough.bar,z.mass x]
  exact flags ⟨_,u x s⟩ ⟨_,u x t⟩ ⟨_,u x j⟩ ⟨_,u x a⟩ ⟨_,u x b⟩ ⟨_,u x c⟩

end Ternary.Jacamar
