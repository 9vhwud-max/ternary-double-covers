import Ternary.CockatielBlend

/-! Keep the directions of lines as well as the crossing edges. -/
namespace Ternary.Cockatiel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def span (L : List (Box 6)) (s a b c : I) := Xij L s a+Xij L s b+Xij L s c
def head (L : List (Box 6)) (s t j : I) := Xi L s+Xi L t+Xi L j

set_option synthInstance.maxSize 8192 in
theorem entries : ∀ S T J A B C : Fin 2,
    let r := A.val+B.val+C.val
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    let p (i : Fin 2) := mark2 2 i A k+mark2 2 i B k+mark2 2 i C k
    let b := has 1 S k+has 1 T k+has 1 J k
    advance k r=762*tag 1 k+216*tag 2 k+372*b ∧
    shelf 1 k r+b=tag 1 k+p S+p T+p J ∧
    b+has 1 A k+has 1 B k+has 1 C k=tag 1 k := by decide +kernel

theorem readout (L : List (Box 6)) (z : Six s t j a b c) :
    Kookaburra.tally L a b c advance=762*C L 1+216*C L 2+372*head L s t j ∧
    Kookaburra.tally L a b c (shelf 1)+head L s t j=C L 1+span L s a b c+span L t a b c+span L j a b c ∧
    head L s t j+Xi L a+Xi L b+Xi L c=C L 1 := by
  have u (x : Box 6) (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  obtain ⟨_,_,sa,sb,sc,_,ta,tb,tc,ja,jb,jc,_⟩ := id z
  unfold span head
  rw [←edge_eq L sa,←edge_eq L sb,←edge_eq L sc,←edge_eq L ta,←edge_eq L tb,
      ←edge_eq L tc,←edge_eq L ja,←edge_eq L jb,←edge_eq L jc]
  simp only [←one_deg]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [nPair,C,Kookaburra.tally,Thornbill.edge,←total_scale,←total_plus] <;>
    apply Sora.same <;> intro x _ <;> simp only [Chough.bar,bothAt,z.mass x] <;>
    have w := entries ⟨_,u x s⟩ ⟨_,u x t⟩ ⟨_,u x j⟩ ⟨_,u x a⟩ ⟨_,u x b⟩ ⟨_,u x c⟩
  · exact w.1
  · exact w.2.1
  exact w.2.2

end Ternary.Cockatiel
