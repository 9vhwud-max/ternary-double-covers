import Ternary.BataraTriangle

/-! Round the two B prices using the same support system. -/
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
theorem cut_0t_ba_25 (D : Field false) (p : Oriented D .T) :
    25 ≤ D.pay (lower24 .A) := by
  apply Classical.byContradiction
  intro no
  have x0 : 81 ≤ D.pay (lower81 .A) := p.low81 .A
  have x1 : 10 ≤ D.pay (deg23 .A) := cut_0t_ka_10 D p
  have x2 : D.pay (lower24 .A) ≤ 24 := by omega
  have row :
      1 * D.pay (lower81 .A) +
      4 * D.pay (deg23 .A) ≤
      5 * D.pay (lower24 .A) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        1 * lower81 .A w +
        4 * deg23 .A w)
        (fun w =>
        5 * lower24 .A w) (by unfold valid6; decide +kernel)
  have bad : 121 ≤ 120 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.mul_le_mul_left 1 x0)
        (Nat.mul_le_mul_left 4 x1))
      (Nat.le_trans row
        (Nat.mul_le_mul_left 5 x2))
  exact (by decide : ¬ 121 ≤ 120) bad

set_option synthInstance.maxSize 8192 in
theorem cut_0t_hb_34 (D : Field false) (p : Oriented D .T) :
    34 ≤ D.pay (lower33 .B) := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 79 ≤ D.pay (front82) := p.forced
  have x3 : 8 ≤ D.pay (lifted (projPair .A .B)) := D.pair_a
  have x4 : 9 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x5 : 9 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x6 : 3 ≤ D.pay (deg6 .J 2) := p.low3 .J
  have x7 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x8 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x9 : 24 ≤ D.pay (lower24 .B) := p.low24 .B (by unfold onRear; decide)
  have x10 : 15 ≤ D.pay (lower14 .C) := cut_0t_ac_15 D p
  have x11 : D.pay (frontTri) ≤ 14 := cut_0t_stj_14 D p
  have x12 : 25 ≤ D.pay (lower24 .A) := cut_0t_ba_25 D p
  have x13 : D.pay (lower33 .B) ≤ 33 := by omega
  have row :
      13 * D.pay (front82) +
      4 * D.pay (lifted (projPair .A .B)) +
      1 * D.pay (lower12 .T .A) +
      8 * D.pay (lower12 .T .B) +
      8 * D.pay (deg6 .J 2) +
      1 * D.pay (lower12 .J .A) +
      4 * D.pay (lower12 .J .B) +
      58 * D.pay (lower24 .B) +
      15 * D.pay (lower14 .C) +
      8 * D.pay (lower24 .A) ≤
      56 * D.pay (layer6 2) +
      46 * D.pay (layer6 3) +
      6 * D.pay (frontTri) +
      40 * D.pay (lower33 .B) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        13 * front82 w +
        4 * lifted (projPair .A .B) w +
        1 * lower12 .T .A w +
        8 * lower12 .T .B w +
        8 * deg6 .J 2 w +
        1 * lower12 .J .A w +
        4 * lower12 .J .B w +
        58 * lower24 .B w +
        15 * lower14 .C w +
        8 * lower24 .A w)
        (fun w =>
        56 * layer6 2 w +
        46 * layer6 3 w +
        6 * frontTri w +
        40 * lower33 .B w) (by unfold valid6; decide +kernel)
  have bad : 3041 ≤ 3032 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 x2)
        (Nat.mul_le_mul_left 4 x3))
        (Nat.mul_le_mul_left 1 x4))
        (Nat.mul_le_mul_left 8 x5))
        (Nat.mul_le_mul_left 8 x6))
        (Nat.mul_le_mul_left 1 x7))
        (Nat.mul_le_mul_left 4 x8))
        (Nat.mul_le_mul_left 58 x9))
        (Nat.mul_le_mul_left 15 x10))
        (Nat.mul_le_mul_left 8 x12))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 56 x0)
        (Nat.mul_le_mul_left 46 x1))
        (Nat.mul_le_mul_left 6 x11))
        (Nat.mul_le_mul_left 40 x13)))
  exact (by decide : ¬ 3041 ≤ 3032) bad

set_option synthInstance.maxSize 8192 in
theorem cut_0t_bb_25 (D : Field false) (p : Oriented D .T) :
    25 ≤ D.pay (lower24 .B) := by
  apply Classical.byContradiction
  intro no
  have x0 : 81 ≤ D.pay (lower81 .B) := p.low81 .B
  have x1 : 34 ≤ D.pay (lower33 .B) := cut_0t_hb_34 D p
  have x2 : D.pay (lower24 .B) ≤ 24 := by omega
  have row :
      1 * D.pay (lower81 .B) +
      4 * D.pay (lower33 .B) ≤
      9 * D.pay (lower24 .B) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        1 * lower81 .B w +
        4 * lower33 .B w)
        (fun w =>
        9 * lower24 .B w) (by unfold valid6; decide +kernel)
  have bad : 217 ≤ 216 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.mul_le_mul_left 1 x0)
        (Nat.mul_le_mul_left 4 x1))
      (Nat.le_trans row
        (Nat.mul_le_mul_left 9 x2))
  exact (by decide : ¬ 217 ≤ 216) bad

end Ternary.Batara
