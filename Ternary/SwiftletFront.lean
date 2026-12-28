import Ternary.MotacillaCompare

/-! Different centres, lines along the common J pair. -/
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
theorem reject_1t (D : Field true) (p : Oriented D .T) :
    False := by
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 24 ≤ D.pay (lifted (projPair .T .J)) := D.pair_j
  have x3 : 3 ≤ D.pay (joint6 .S .C 2) := p.centre1
  have x4 : 4 ≤ D.pay (projPair .A .B) := D.pair_ab
  have x5 : 3 ≤ D.pay (joint6 .S .A 2) := p.centre2
  have x6 : 4 ≤ D.pay (projPair .B .C) := D.pair_bc
  have x7 : 9 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x8 : 9 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x9 : 9 ≤ D.pay (lower12 .T .C) := p.low12 .T .C (by decide)
  have x10 : 3 ≤ D.pay (deg6 .J 2) := p.low3 .J
  have x11 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x12 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x13 : 12 ≤ D.pay (lower12 .J .C) := p.low12 .J .C (by decide)
  have x14 : 3 ≤ D.pay (deg6 .B 2) := p.low3 .B
  have row :
      2 * D.pay (lifted (projPair .T .J)) +
      8 * D.pay (joint6 .S .C 2) +
      4 * D.pay (projPair .A .B) +
      8 * D.pay (joint6 .S .A 2) +
      4 * D.pay (projPair .B .C) +
      1 * D.pay (lower12 .T .A) +
      1 * D.pay (lower12 .T .B) +
      1 * D.pay (lower12 .T .C) +
      2 * D.pay (deg6 .J 2) +
      1 * D.pay (lower12 .J .A) +
      1 * D.pay (lower12 .J .B) +
      1 * D.pay (lower12 .J .C) +
      2 * D.pay (deg6 .B 2) ≤
      10 * D.pay (layer6 2) +
      4 * D.pay (layer6 3) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        2 * lifted (projPair .T .J) w +
        8 * joint6 .S .C 2 w +
        4 * projPair .A .B w +
        8 * joint6 .S .A 2 w +
        4 * projPair .B .C w +
        1 * lower12 .T .A w +
        1 * lower12 .T .B w +
        1 * lower12 .T .C w +
        2 * deg6 .J 2 w +
        1 * lower12 .J .A w +
        1 * lower12 .J .B w +
        1 * lower12 .J .C w +
        2 * deg6 .B 2 w)
        (fun w =>
        10 * layer6 2 w +
        4 * layer6 3 w) (by unfold valid6; decide +kernel)
  have bad : 203 ≤ 198 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 x2)
        (Nat.mul_le_mul_left 8 x3))
        (Nat.mul_le_mul_left 4 x4))
        (Nat.mul_le_mul_left 8 x5))
        (Nat.mul_le_mul_left 4 x6))
        (Nat.mul_le_mul_left 1 x7))
        (Nat.mul_le_mul_left 1 x8))
        (Nat.mul_le_mul_left 1 x9))
        (Nat.mul_le_mul_left 2 x10))
        (Nat.mul_le_mul_left 1 x11))
        (Nat.mul_le_mul_left 1 x12))
        (Nat.mul_le_mul_left 1 x13))
        (Nat.mul_le_mul_left 2 x14))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.mul_le_mul_left 10 x0)
        (Nat.mul_le_mul_left 4 x1)))
  exact (by decide : ¬ 203 ≤ 198) bad

end Ternary.Swiftlet
