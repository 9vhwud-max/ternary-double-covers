import Ternary.SwiftletSpare

/-! Different centres, lines along one of the two centres. -/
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
theorem cut_1c_na_5 (D : Field true) (p : Oriented D .C) :
    5 ≤ D.pay (deg6 .A 2) := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 3 ≤ D.pay (deg6 .S 2) := D.base.2.2.1
  have x3 : 82 ≤ D.pay (front82) := p.forced
  have x4 : 4 ≤ D.pay (projPair .A .B) := D.pair_ab
  have x5 : 4 ≤ D.pay (projPair .B .C) := D.pair_bc
  have x6 : 12 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x7 : 12 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x8 : 9 ≤ D.pay (lower12 .T .C) := p.low12 .T .C (by decide)
  have x9 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x10 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x11 : 9 ≤ D.pay (lower12 .J .C) := p.low12 .J .C (by decide)
  have x12 : 81 ≤ D.pay (lower81 .A) := p.low81 .A
  have x13 : 16 ≤ D.pay (lower24 .C) := p.low24 .C (by unfold onRear; decide)
  have x14 : D.pay (deg6 .A 2) ≤ 4 := by omega
  have row :
      3 * D.pay (deg6 .S 2) +
      18 * D.pay (front82) +
      12 * D.pay (projPair .A .B) +
      24 * D.pay (projPair .B .C) +
      3 * D.pay (lower12 .T .A) +
      9 * D.pay (lower12 .T .B) +
      6 * D.pay (lower12 .T .C) +
      3 * D.pay (lower12 .J .A) +
      9 * D.pay (lower12 .J .B) +
      6 * D.pay (lower12 .J .C) +
      4 * D.pay (lower81 .A) +
      6 * D.pay (lower24 .C) ≤
      72 * D.pay (layer6 2) +
      72 * D.pay (layer6 3) +
      17 * D.pay (deg6 .A 2) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        3 * deg6 .S 2 w +
        18 * front82 w +
        12 * projPair .A .B w +
        24 * projPair .B .C w +
        3 * lower12 .T .A w +
        9 * lower12 .T .B w +
        6 * lower12 .T .C w +
        3 * lower12 .J .A w +
        9 * lower12 .J .B w +
        6 * lower12 .J .C w +
        4 * lower81 .A w +
        6 * lower24 .C w)
        (fun w =>
        72 * layer6 2 w +
        72 * layer6 3 w +
        17 * deg6 .A 2 w) (by unfold valid6; decide +kernel)
  have bad : 2445 ≤ 2444 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 x2)
        (Nat.mul_le_mul_left 18 x3))
        (Nat.mul_le_mul_left 12 x4))
        (Nat.mul_le_mul_left 24 x5))
        (Nat.mul_le_mul_left 3 x6))
        (Nat.mul_le_mul_left 9 x7))
        (Nat.mul_le_mul_left 6 x8))
        (Nat.mul_le_mul_left 3 x9))
        (Nat.mul_le_mul_left 9 x10))
        (Nat.mul_le_mul_left 6 x11))
        (Nat.mul_le_mul_left 4 x12))
        (Nat.mul_le_mul_left 6 x13))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 x0)
        (Nat.mul_le_mul_left 72 x1))
        (Nat.mul_le_mul_left 17 x14)))
  exact (by decide : ¬ 2445 ≤ 2444) bad

set_option synthInstance.maxSize 8192 in
theorem reject_1c (D : Field true) (p : Oriented D .C) :
    False := by
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 3 ≤ D.pay (deg6 .S 2) := D.base.2.2.1
  have x3 : 82 ≤ D.pay (front82) := p.forced
  have x4 : 4 ≤ D.pay (projPair .A .B) := D.pair_ab
  have x5 : 4 ≤ D.pay (projPair .B .C) := D.pair_bc
  have x6 : 12 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x7 : 12 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x8 : 9 ≤ D.pay (lower12 .T .C) := p.low12 .T .C (by decide)
  have x9 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x10 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x11 : 9 ≤ D.pay (lower12 .J .C) := p.low12 .J .C (by decide)
  have x12 : 24 ≤ D.pay (lower24 .A) := p.low24 .A (by unfold onRear; decide)
  have x13 : 81 ≤ D.pay (lower81 .B) := p.low81 .B
  have x14 : 57 ≤ D.pay (lower81 .C) := p.low81 .C
  have x15 : 5 ≤ D.pay (deg6 .A 2) := cut_1c_na_5 D p
  have row :
      70 * D.pay (deg6 .S 2) +
      142 * D.pay (front82) +
      164 * D.pay (projPair .A .B) +
      164 * D.pay (projPair .B .C) +
      37 * D.pay (lower12 .T .A) +
      101 * D.pay (lower12 .T .B) +
      37 * D.pay (lower12 .T .C) +
      63 * D.pay (lower12 .J .A) +
      23 * D.pay (lower12 .J .B) +
      63 * D.pay (lower12 .J .C) +
      42 * D.pay (lower24 .A) +
      6 * D.pay (lower81 .B) +
      14 * D.pay (lower81 .C) +
      28 * D.pay (deg6 .A 2) ≤
      608 * D.pay (layer6 2) +
      568 * D.pay (layer6 3) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        70 * deg6 .S 2 w +
        142 * front82 w +
        164 * projPair .A .B w +
        164 * projPair .B .C w +
        37 * lower12 .T .A w +
        101 * lower12 .T .B w +
        37 * lower12 .T .C w +
        63 * lower12 .J .A w +
        23 * lower12 .J .B w +
        63 * lower12 .J .C w +
        42 * lower24 .A w +
        6 * lower81 .B w +
        14 * lower81 .C w +
        28 * deg6 .A 2 w)
        (fun w =>
        608 * layer6 2 w +
        568 * layer6 3 w) (by unfold valid6; decide +kernel)
  have bad : 19186 ≤ 19184 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 x2)
        (Nat.mul_le_mul_left 142 x3))
        (Nat.mul_le_mul_left 164 x4))
        (Nat.mul_le_mul_left 164 x5))
        (Nat.mul_le_mul_left 37 x6))
        (Nat.mul_le_mul_left 101 x7))
        (Nat.mul_le_mul_left 37 x8))
        (Nat.mul_le_mul_left 63 x9))
        (Nat.mul_le_mul_left 23 x10))
        (Nat.mul_le_mul_left 63 x11))
        (Nat.mul_le_mul_left 42 x12))
        (Nat.mul_le_mul_left 6 x13))
        (Nat.mul_le_mul_left 14 x14))
        (Nat.mul_le_mul_left 28 x15))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.mul_le_mul_left 608 x0)
        (Nat.mul_le_mul_left 568 x1)))
  exact (by decide : ¬ 19186 ≤ 19184) bad

end Ternary.Swiftlet
