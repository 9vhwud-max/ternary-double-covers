import Ternary.JuniperCentre

/-! Capacity four on each rank-three support, including all codegree charges. -/
namespace Ternary.Bluejay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def tripleFlag (p q r k : Nat) := if k=3 ∧ p=1 ∧ q=1 ∧ r=1 then 1 else 0
def edgeFlag (p q k : Nat) := if k=3 ∧ p=1 ∧ q=1 then 1 else 0

set_option synthInstance.maxSize 8192 in
theorem triple_credit : ∀ S T J A B C : Fin 2,
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    4*(tripleFlag S T J k+tripleFlag A T J k+tripleFlag S A B k)+
    2*(edgeFlag T B k+edgeFlag J B k)+edgeFlag S C k+edgeFlag A C k+
    2*(if k=3 ∧ C.val=1 then 1 else 0) ≤
    4*(if k=3 then 1 else 0) := by
  decide +kernel

theorem triple_capacity (e : Six s t j a b c) (L : List (Box 6)) :
    4*(tri L s t j+tri L a t j+tri L s a b)+
    2*(Thornbill.edge L t b 3+Thornbill.edge L j b 3)+Thornbill.edge L s c 3+
    Thornbill.edge L a c 3+2*nPair L c 3≤4*C L 3 := by
  simp only [Kingbird.tri,Thornbill.edge,nPair,C,←total_scale,←total_plus]
  apply total_le; intro x _
  have f (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  simp only [Kingbird.pin,bothAt,Chough.bar,e.mass x]
  exact triple_credit ⟨_,f s⟩ ⟨_,f t⟩ ⟨_,f j⟩ ⟨_,f a⟩ ⟨_,f b⟩ ⟨_,f c⟩

end Ternary.Bluejay
