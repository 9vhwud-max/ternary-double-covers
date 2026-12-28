import Ternary.LorikeetDegree

/-! A forced triple and the final common-centre charge. -/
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
theorem cut_0c_rtc_1 (D : Field false) (p : Oriented D .C) :
    1 ≤ D.pay (joint6 .T .C 3) := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 82 ≤ D.pay (front82) := p.forced
  have x3 : 12 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x4 : 12 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x5 : 9 ≤ D.pay (lower12 .T .C) := p.low12 .T .C (by decide)
  have x6 : 3 ≤ D.pay (deg6 .J 2) := p.low3 .J
  have x7 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x8 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x9 : 81 ≤ D.pay (lower81 .A) := p.low81 .A
  have x10 : 81 ≤ D.pay (lower81 .B) := p.low81 .B
  have x11 : 11 ≤ D.pay (lower14 .C) := cut_0c_ac_11 D p
  have x12 : D.pay (lower14 .B) ≤ 14 := cut_0c_ab_14 D p
  have x13 : 6 ≤ D.pay (deg23 .C) := cut_0c_kc_6 D p
  have x14 : D.pay (joint6 .T .C 3) ≤ 0 := by omega
  have row :
      20 * D.pay (front82) +
      7 * D.pay (lower12 .T .A) +
      3 * D.pay (lower12 .T .B) +
      5 * D.pay (lower12 .T .C) +
      5 * D.pay (deg6 .J 2) +
      7 * D.pay (lower12 .J .A) +
      3 * D.pay (lower12 .J .B) +
      2 * D.pay (lower81 .A) +
      22 * D.pay (lower81 .B) +
      7 * D.pay (lower14 .C) +
      19 * D.pay (deg23 .C) ≤
      78 * D.pay (layer6 2) +
      80 * D.pay (layer6 3) +
      104 * D.pay (lower14 .B) +
      10 * D.pay (joint6 .T .C 3) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        20 * front82 w +
        7 * lower12 .T .A w +
        3 * lower12 .T .B w +
        5 * lower12 .T .C w +
        5 * deg6 .J 2 w +
        7 * lower12 .J .A w +
        3 * lower12 .J .B w +
        2 * lower81 .A w +
        22 * lower81 .B w +
        7 * lower14 .C w +
        19 * deg23 .C w)
        (fun w =>
        78 * layer6 2 w +
        80 * layer6 3 w +
        104 * lower14 .B w +
        10 * joint6 .T .C 3 w) (by unfold valid6; decide +kernel)
  have bad : 4075 ≤ 4074 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 x2)
        (Nat.mul_le_mul_left 7 x3))
        (Nat.mul_le_mul_left 3 x4))
        (Nat.mul_le_mul_left 5 x5))
        (Nat.mul_le_mul_left 5 x6))
        (Nat.mul_le_mul_left 7 x7))
        (Nat.mul_le_mul_left 3 x8))
        (Nat.mul_le_mul_left 2 x9))
        (Nat.mul_le_mul_left 22 x10))
        (Nat.mul_le_mul_left 7 x11))
        (Nat.mul_le_mul_left 19 x13))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 x0)
        (Nat.mul_le_mul_left 80 x1))
        (Nat.mul_le_mul_left 104 x12))
        (Nat.mul_le_mul_left 10 x14)))
  exact (by decide : ¬ 4075 ≤ 4074) bad

set_option synthInstance.maxSize 8192 in
theorem reject_0c (D : Field false) (p : Oriented D .C) :
    False := by
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 82 ≤ D.pay (front82) := p.forced
  have x3 : 3 ≤ D.pay (deg6 .T 2) := p.low3 .T
  have x4 : 12 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x5 : 12 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x6 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x7 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x8 : 9 ≤ D.pay (lower12 .J .C) := p.low12 .J .C (by decide)
  have x9 : 81 ≤ D.pay (lower81 .A) := p.low81 .A
  have x10 : 81 ≤ D.pay (lower81 .B) := p.low81 .B
  have x11 : 11 ≤ D.pay (lower14 .C) := cut_0c_ac_11 D p
  have x12 : D.pay (lower14 .B) ≤ 14 := cut_0c_ab_14 D p
  have x13 : 1 ≤ D.pay (joint6 .T .C 3) := cut_0c_rtc_1 D p
  have row :
      80 * D.pay (front82) +
      19 * D.pay (deg6 .T 2) +
      28 * D.pay (lower12 .T .A) +
      12 * D.pay (lower12 .T .B) +
      28 * D.pay (lower12 .J .A) +
      12 * D.pay (lower12 .J .B) +
      19 * D.pay (lower12 .J .C) +
      8 * D.pay (lower81 .A) +
      88 * D.pay (lower81 .B) +
      66 * D.pay (lower14 .C) +
      38 * D.pay (joint6 .T .C 3) ≤
      311 * D.pay (layer6 2) +
      320 * D.pay (layer6 3) +
      416 * D.pay (lower14 .B) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        80 * front82 w +
        19 * deg6 .T 2 w +
        28 * lower12 .T .A w +
        12 * lower12 .T .B w +
        28 * lower12 .J .A w +
        12 * lower12 .J .B w +
        19 * lower12 .J .C w +
        8 * lower81 .A w +
        88 * lower81 .B w +
        66 * lower14 .C w +
        38 * joint6 .T .C 3 w)
        (fun w =>
        311 * layer6 2 w +
        320 * layer6 3 w +
        416 * lower14 .B w) (by unfold valid6; decide +kernel)
  have bad : 16288 ≤ 16285 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 x2)
        (Nat.mul_le_mul_left 19 x3))
        (Nat.mul_le_mul_left 28 x4))
        (Nat.mul_le_mul_left 12 x5))
        (Nat.mul_le_mul_left 28 x6))
        (Nat.mul_le_mul_left 12 x7))
        (Nat.mul_le_mul_left 19 x8))
        (Nat.mul_le_mul_left 8 x9))
        (Nat.mul_le_mul_left 88 x10))
        (Nat.mul_le_mul_left 66 x11))
        (Nat.mul_le_mul_left 38 x13))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 311 x0)
        (Nat.mul_le_mul_left 320 x1))
        (Nat.mul_le_mul_left 416 x12)))
  exact (by decide : ¬ 16288 ≤ 16285) bad

end Ternary.Lorikeet
