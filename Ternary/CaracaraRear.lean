import Ternary.CaracaraCuts

/-! Large front projections are unavailable on the three rear axes. -/
namespace Ternary.Caracara
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def has (r i k : Nat) := if k=r ∧ i=1 then 1 else 0
def mark2 (r i j k : Nat) := if k=r ∧ i=1 ∧ j=1 then 1 else 0

set_option synthInstance.maxSize 8192 in
theorem table : ∀ (S T J A B C : Fin 2),
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    let h (r : Nat) := has r A k+has r B k+has r C k
    let p (r : Nat) := mark2 r S A k+mark2 r S B k+mark2 r S C k
    let q := if k=3 ∧ S.val=1 ∧ T.val=1 ∧ J.val=1 then 1 else 0
    h 1+has 1 S k ≤ (if k=1 then 1 else 0) ∧
    h 2+has 2 S k+2*mark2 2 T J k≤2*(if k=2 then 1 else 0) ∧
    h 2+2*mark2 2 T J k+2*mark2 2 S J k≤2*(if k=2 then 1 else 0) ∧
    p 2≤has 2 S k ∧
    2*h 3+p 3+6*q≤6*(if k=3 then 1 else 0) := by decide +kernel

theorem capacity (L : List (Box 6)) (z : Six s t j a b c) :
    band L a b c 1+nPair L s 1≤C L 1 ∧
    band L a b c 2+nPair L s 2+2*Xij L t j≤2*C L 2 ∧
    band L a b c 2+2*Xij L t j+2*Xij L s j≤2*C L 2 ∧
    bridges L s a b c 2≤nPair L s 2 ∧
    2*band L a b c 3+bridges L s a b c 3+6*tri L s t j≤6*C L 3 := by
  have u (x : Box 6) (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  rw [←edge_eq L z.2.2.2.2.2.1,←edge_eq L z.2.1]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [Kingbird.tri,band,bridges,Thornbill.edge,nPair,C,←total_scale,←total_plus] <;>
    apply total_le <;> intro x _ <;> simp only [Kingbird.pin,bothAt,Chough.bar,z.mass x] <;>
    have w := table ⟨_,u x s⟩ ⟨_,u x t⟩ ⟨_,u x j⟩ ⟨_,u x a⟩ ⟨_,u x b⟩ ⟨_,u x c⟩
  · exact w.1
  · exact w.2.1
  · exact w.2.2.1
  · exact w.2.2.2.1
  exact w.2.2.2.2

end Ternary.Caracara
