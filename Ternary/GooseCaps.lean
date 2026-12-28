import Ternary.GooseFree

/-! Two complementary ways of counting the same triple occurrences. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def arcs (L : List (Box 6)) (s t j b : I) :=
  Thornbill.edge L s b 3+Thornbill.edge L t b 3+Thornbill.edge L j b 3

def hits3B (S T J B k : Nat) :=
  Bluejay.edgeFlag S B k+Bluejay.edgeFlag T B k+Bluejay.edgeFlag J B k

set_option synthInstance.maxSize 8192 in
theorem caps : ∀ (S T J A B C : Fin 2),
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    let p := 2*Bluejay.tripleFlag S T J k+hits3B S T J B k+
      (if k=3 ∧ C.val=1 then 1 else 0)
    p+hits3B S T J A k ≤ 2*(if k=3 then 1 else 0) ∧
    p+(if k=3 ∧ A.val=1 then 1 else 0) ≤ 2*(if k=3 then 1 else 0) := by
  decide +kernel

theorem capacities (z : Six s t j a b c) (L : List (Box 6)) :
    2*tri L s t j+arcs L s t j b+nPair L c 3+arcs L s t j a ≤ 2*C L 3 ∧
    2*tri L s t j+arcs L s t j b+nPair L c 3+nPair L a 3 ≤ 2*C L 3 := by
  have u (x : Box 6) (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  constructor <;> simp only [Kingbird.tri,arcs,Thornbill.edge,nPair,C,←total_scale,←total_plus] <;>
    apply total_le <;> intro x _ <;> simp only [Kingbird.pin,bothAt,Chough.bar,z.mass x] <;>
    have h := caps ⟨_,u x s⟩ ⟨_,u x t⟩ ⟨_,u x j⟩ ⟨_,u x a⟩ ⟨_,u x b⟩ ⟨_,u x c⟩
  · exact h.1
  exact h.2

theorem lift_arc (f : Frame L s u a b c t j) (k : Xij L a b=0) :
    4≤Thornbill.edge L s b 3 := by
  have z : tri L s a b≤Thornbill.edge L s b 3 := by
    apply total_le; intro x _
    unfold Kingbird.pin bothAt
    split <;> split <;> grind
  have := lift_pair f
  omega

end Ternary.Goose
