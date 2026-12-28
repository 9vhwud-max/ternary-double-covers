import Ternary.SwiftletCommon

/-! Common centre with lines along the complementary pair. -/
namespace Ternary.Lorikeet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Motacilla Swiftlet
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}

variable {δ₀ : Bool}
set_option synthInstance.maxSize 8192 in
theorem reject_0a (D : Field false) (p : Oriented D .A) :
    False := by
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 82 ≤ D.pay (front82) := p.forced
  have x3 : 8 ≤ D.pay (lifted (projPair .A .B)) := D.pair_a
  have x4 : 3 ≤ D.pay (deg6 .T 2) := p.low3 .T
  have x5 : 9 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x6 : 12 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x7 : 3 ≤ D.pay (deg6 .J 2) := p.low3 .J
  have x8 : 9 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x9 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x10 : 10 ≤ D.pay (lower14 .A) := p.low14 .A (by unfold onRear; decide)
  have x11 : 81 ≤ D.pay (lower81 .B) := p.low81 .B
  have x12 : 33 ≤ D.pay (lower33 .C) := p.low33 .C (by unfold onRear; decide)
  have x13 : 24 ≤ D.pay (lower24 .C) := p.low24 .C (by unfold onRear; decide)
  have row :
      80 * D.pay (front82) +
      24 * D.pay (lifted (projPair .A .B)) +
      28 * D.pay (deg6 .T 2) +
      27 * D.pay (lower12 .T .A) +
      25 * D.pay (lower12 .T .B) +
      28 * D.pay (deg6 .J 2) +
      27 * D.pay (lower12 .J .A) +
      25 * D.pay (lower12 .J .B) +
      52 * D.pay (lower14 .A) +
      10 * D.pay (lower81 .B) +
      20 * D.pay (lower33 .C) +
      35 * D.pay (lower24 .C) ≤
      345 * D.pay (layer6 2) +
      320 * D.pay (layer6 3) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        80 * front82 w +
        24 * lifted (projPair .A .B) w +
        28 * deg6 .T 2 w +
        27 * lower12 .T .A w +
        25 * lower12 .T .B w +
        28 * deg6 .J 2 w +
        27 * lower12 .J .A w +
        25 * lower12 .J .B w +
        52 * lower14 .A w +
        10 * lower81 .B w +
        20 * lower33 .C w +
        35 * lower24 .C w)
        (fun w =>
        345 * layer6 2 w +
        320 * layer6 3 w) (by unfold valid6; decide +kernel)
  have bad : 10836 ≤ 10835 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 x2)
        (Nat.mul_le_mul_left 24 x3))
        (Nat.mul_le_mul_left 28 x4))
        (Nat.mul_le_mul_left 27 x5))
        (Nat.mul_le_mul_left 25 x6))
        (Nat.mul_le_mul_left 28 x7))
        (Nat.mul_le_mul_left 27 x8))
        (Nat.mul_le_mul_left 25 x9))
        (Nat.mul_le_mul_left 52 x10))
        (Nat.mul_le_mul_left 10 x11))
        (Nat.mul_le_mul_left 20 x12))
        (Nat.mul_le_mul_left 35 x13))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.mul_le_mul_left 345 x0)
        (Nat.mul_le_mul_left 320 x1)))
  exact (by decide : ¬ 10836 ≤ 10835) bad

end Ternary.Lorikeet
