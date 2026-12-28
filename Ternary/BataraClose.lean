import Ternary.BataraUpper

/-! Final price gap with common centre and lines along J. -/
namespace Ternary.Batara
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Motacilla Swiftlet Lorikeet
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}

variable {δ₀ : Bool}
set_option synthInstance.maxSize 8192 in
theorem reject_0t (D : Field false) (p : Oriented D .T) :
    False := by
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 3 ≤ D.pay (deg6 .S 2) := D.base.2.2.1
  have x3 : 79 ≤ D.pay (front82) := p.forced
  have x4 : 9 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x5 : 9 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x6 : 3 ≤ D.pay (deg6 .J 2) := p.low3 .J
  have x7 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x8 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x9 : 12 ≤ D.pay (lower12 .J .C) := p.low12 .J .C (by decide)
  have x10 : 33 ≤ D.pay (lower33 .C) := p.low33 .C (by unfold onRear; decide)
  have x11 : D.pay (frontTri) ≤ 14 := cut_0t_stj_14 D p
  have x12 : 25 ≤ D.pay (lower24 .A) := cut_0t_ba_25 D p
  have x13 : 25 ≤ D.pay (lower24 .B) := cut_0t_bb_25 D p
  have x14 : D.pay (deg23 .S) ≤ 20 := cut_0t_S_20 D p
  have row :
      3 * D.pay (deg6 .S 2) +
      22 * D.pay (front82) +
      2 * D.pay (lower12 .T .A) +
      2 * D.pay (lower12 .T .B) +
      7 * D.pay (deg6 .J 2) +
      1 * D.pay (lower12 .J .A) +
      1 * D.pay (lower12 .J .B) +
      1 * D.pay (lower12 .J .C) +
      8 * D.pay (lower33 .C) +
      10 * D.pay (lower24 .A) +
      10 * D.pay (lower24 .B) ≤
      66 * D.pay (layer6 2) +
      70 * D.pay (layer6 3) +
      4 * D.pay (frontTri) +
      14 * D.pay (deg23 .S) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        3 * deg6 .S 2 w +
        22 * front82 w +
        2 * lower12 .T .A w +
        2 * lower12 .T .B w +
        7 * deg6 .J 2 w +
        1 * lower12 .J .A w +
        1 * lower12 .J .B w +
        1 * lower12 .J .C w +
        8 * lower33 .C w +
        10 * lower24 .A w +
        10 * lower24 .B w)
        (fun w =>
        66 * layer6 2 w +
        70 * layer6 3 w +
        4 * frontTri w +
        14 * deg23 .S w) (by unfold valid6; decide +kernel)
  have bad : 2604 ≤ 2602 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 x2)
        (Nat.mul_le_mul_left 22 x3))
        (Nat.mul_le_mul_left 2 x4))
        (Nat.mul_le_mul_left 2 x5))
        (Nat.mul_le_mul_left 7 x6))
        (Nat.mul_le_mul_left 1 x7))
        (Nat.mul_le_mul_left 1 x8))
        (Nat.mul_le_mul_left 1 x9))
        (Nat.mul_le_mul_left 8 x10))
        (Nat.mul_le_mul_left 10 x12))
        (Nat.mul_le_mul_left 10 x13))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 x0)
        (Nat.mul_le_mul_left 70 x1))
        (Nat.mul_le_mul_left 4 x11))
        (Nat.mul_le_mul_left 14 x14)))
  exact (by decide : ¬ 2604 ≤ 2602) bad

end Ternary.Batara
