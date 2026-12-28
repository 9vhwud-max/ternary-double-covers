import Ternary.SwiftletFront

/-! Different centres, lines along the spare rear axis. -/
namespace Ternary.Swiftlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Motacilla
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}

variable {δ₀ : Bool}
set_option synthInstance.maxSize 8192 in
theorem reject_1b (D : Field true) (p : Oriented D .B) :
    False := by
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 82 ≤ D.pay (front82) := p.forced
  have x3 : 24 ≤ D.pay (lifted (projPair .T .J)) := D.pair_j
  have x4 : 3 ≤ D.pay (joint6 .S .C 2) := p.centre1
  have x5 : 4 ≤ D.pay (projPair .A .B) := D.pair_ab
  have x6 : 3 ≤ D.pay (joint6 .S .A 2) := p.centre2
  have x7 : 4 ≤ D.pay (projPair .B .C) := D.pair_bc
  have x8 : 12 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x9 : 9 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x10 : 12 ≤ D.pay (lower12 .T .C) := p.low12 .T .C (by decide)
  have x11 : 3 ≤ D.pay (deg6 .J 2) := p.low3 .J
  have x12 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x13 : 9 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x14 : 12 ≤ D.pay (lower12 .J .C) := p.low12 .J .C (by decide)
  have x15 : 81 ≤ D.pay (lower81 .A) := p.low81 .A
  have x16 : 81 ≤ D.pay (lower81 .C) := p.low81 .C
  have row :
      24 * D.pay (front82) +
      10 * D.pay (lifted (projPair .T .J)) +
      30 * D.pay (joint6 .S .C 2) +
      44 * D.pay (projPair .A .B) +
      30 * D.pay (joint6 .S .A 2) +
      44 * D.pay (projPair .B .C) +
      11 * D.pay (lower12 .T .A) +
      21 * D.pay (lower12 .T .B) +
      11 * D.pay (lower12 .T .C) +
      8 * D.pay (deg6 .J 2) +
      11 * D.pay (lower12 .J .A) +
      13 * D.pay (lower12 .J .B) +
      11 * D.pay (lower12 .J .C) +
      4 * D.pay (lower81 .A) +
      4 * D.pay (lower81 .C) ≤
      144 * D.pay (layer6 2) +
      116 * D.pay (layer6 3) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        24 * front82 w +
        10 * lifted (projPair .T .J) w +
        30 * joint6 .S .C 2 w +
        44 * projPair .A .B w +
        30 * joint6 .S .A 2 w +
        44 * projPair .B .C w +
        11 * lower12 .T .A w +
        21 * lower12 .T .B w +
        11 * lower12 .T .C w +
        8 * deg6 .J 2 w +
        11 * lower12 .J .A w +
        13 * lower12 .J .B w +
        11 * lower12 .J .C w +
        4 * lower81 .A w +
        4 * lower81 .C w)
        (fun w =>
        144 * layer6 2 w +
        116 * layer6 3 w) (by unfold valid6; decide +kernel)
  have bad : 4246 ≤ 4136 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 x2)
        (Nat.mul_le_mul_left 10 x3))
        (Nat.mul_le_mul_left 30 x4))
        (Nat.mul_le_mul_left 44 x5))
        (Nat.mul_le_mul_left 30 x6))
        (Nat.mul_le_mul_left 44 x7))
        (Nat.mul_le_mul_left 11 x8))
        (Nat.mul_le_mul_left 21 x9))
        (Nat.mul_le_mul_left 11 x10))
        (Nat.mul_le_mul_left 8 x11))
        (Nat.mul_le_mul_left 11 x12))
        (Nat.mul_le_mul_left 13 x13))
        (Nat.mul_le_mul_left 11 x14))
        (Nat.mul_le_mul_left 4 x15))
        (Nat.mul_le_mul_left 4 x16))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.mul_le_mul_left 144 x0)
        (Nat.mul_le_mul_left 116 x1)))
  exact (by decide : ¬ 4246 ≤ 4136) bad

end Ternary.Swiftlet
