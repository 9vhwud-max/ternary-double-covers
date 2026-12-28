import Ternary.PrionbirdPrices

/-! The two frame constraints on each parent occurrence. -/
namespace Ternary.Prionbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem Hinge.allow_hit (D : Hinge) {x : Box 6} (p : x∈D.L) :
    allowed (bit x D.t) (bit x D.j) (ht x D.s D.u)
      (bit x D.a+bit x D.b+bit x D.c) := by
  intro u
  rw [← back_eq D.order x]
  exact J_shape D.one p u

theorem Hinge.per_box (D : Hinge) {x : Box 6} (p : x∈D.L) :
    let S := bit x D.s
    let T := bit x D.t
    let J := bit x D.j
    let A := bit x D.a
    let B := bit x D.b
    let C := bit x D.c
    let U := ht x D.s D.u
    let V := ht x D.a D.v
    charge1 S T J A B C U V (pairs x)≤credit1 A B C U V (pairs x) ∧
    charge2 S T J A B C U V (pairs x)≤credit2 A B C U V (pairs x) := by
  have b (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  have d (i : I) (y : Letter) : ht x i y<2 := by have := hit_cases x i y; omega
  rw [D.order.mass x]
  exact numeric125 ⟨_,b D.s⟩ ⟨_,b D.t⟩ ⟨_,b D.j⟩
    ⟨_,b D.a⟩ ⟨_,b D.b⟩ ⟨_,b D.c⟩ ⟨_,d D.s D.u⟩ ⟨_,d D.a D.v⟩
    (D.allow_hit p) (D.rev.allow_hit p)

end Ternary.Prionbird
