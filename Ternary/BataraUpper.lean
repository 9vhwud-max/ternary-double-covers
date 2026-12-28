import Ternary.BataraLower

/-! Second exchange pins the degree on the cut axis. -/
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
theorem cut_0t_dt_18 (D : Field false) (p : Oriented D .T) :
    18 ≤ D.pay (deg23 .T) := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 79 ≤ D.pay (front82) := p.forced
  have x3 : 9 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x4 : 9 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x5 : 9 ≤ D.pay (lower12 .T .C) := p.low12 .T .C (by decide)
  have x6 : 81 ≤ D.pay (lower81 .A) := p.low81 .A
  have x7 : 81 ≤ D.pay (lower81 .B) := p.low81 .B
  have x8 : 33 ≤ D.pay (lower33 .C) := p.low33 .C (by unfold onRear; decide)
  have x9 : 15 ≤ D.pay (lower14 .C) := cut_0t_ac_15 D p
  have x10 : D.pay (deg23 .S) ≤ 21 := cut_0t_S_21 D p
  have x11 : D.pay (deg23 .T) ≤ 17 := by omega
  have row :
      32 * D.pay (front82) +
      10 * D.pay (lower12 .T .A) +
      10 * D.pay (lower12 .T .B) +
      10 * D.pay (lower12 .T .C) +
      2 * D.pay (lower81 .A) +
      2 * D.pay (lower81 .B) +
      1 * D.pay (lower33 .C) +
      9 * D.pay (lower14 .C) ≤
      64 * D.pay (layer6 2) +
      56 * D.pay (layer6 3) +
      32 * D.pay (deg23 .S) +
      40 * D.pay (deg23 .T) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        32 * front82 w +
        10 * lower12 .T .A w +
        10 * lower12 .T .B w +
        10 * lower12 .T .C w +
        2 * lower81 .A w +
        2 * lower81 .B w +
        1 * lower33 .C w +
        9 * lower14 .C w)
        (fun w =>
        64 * layer6 2 w +
        56 * layer6 3 w +
        32 * deg23 .S w +
        40 * deg23 .T w) (by unfold valid6; decide +kernel)
  have bad : 3290 ≤ 3288 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 x2)
        (Nat.mul_le_mul_left 10 x3))
        (Nat.mul_le_mul_left 10 x4))
        (Nat.mul_le_mul_left 10 x5))
        (Nat.mul_le_mul_left 2 x6))
        (Nat.mul_le_mul_left 2 x7))
        (Nat.mul_le_mul_left 1 x8))
        (Nat.mul_le_mul_left 9 x9))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 x0)
        (Nat.mul_le_mul_left 56 x1))
        (Nat.mul_le_mul_left 32 x10))
        (Nat.mul_le_mul_left 40 x11)))
  exact (by decide : ¬ 3290 ≤ 3288) bad

set_option synthInstance.maxSize 8192 in
theorem cut_0t_S_20 (D : Field false) (p : Oriented D .T) :
    D.pay (deg23 .S) ≤ 20 := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x3 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x4 : 12 ≤ D.pay (lower12 .J .C) := p.low12 .J .C (by decide)
  have x5 : 33 ≤ D.pay (lower33 .C) := p.low33 .C (by unfold onRear; decide)
  have x6 : 15 ≤ D.pay (lower14 .C) := cut_0t_ac_15 D p
  have x7 : 18 ≤ D.pay (deg23 .T) := cut_0t_dt_18 D p
  have x8 : 25 ≤ D.pay (lower24 .A) := cut_0t_ba_25 D p
  have x9 : 25 ≤ D.pay (lower24 .B) := cut_0t_bb_25 D p
  have x10 : 21 ≤ D.pay (deg23 .S) := by omega
  have row :
      2 * D.pay (lower12 .J .A) +
      2 * D.pay (lower12 .J .B) +
      2 * D.pay (lower12 .J .C) +
      1 * D.pay (lower33 .C) +
      1 * D.pay (lower14 .C) +
      8 * D.pay (deg23 .T) +
      2 * D.pay (lower24 .A) +
      2 * D.pay (lower24 .B) +
      8 * D.pay (deg23 .S) ≤
      16 * D.pay (layer6 2) +
      16 * D.pay (layer6 3) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        2 * lower12 .J .A w +
        2 * lower12 .J .B w +
        2 * lower12 .J .C w +
        1 * lower33 .C w +
        1 * lower14 .C w +
        8 * deg23 .T w +
        2 * lower24 .A w +
        2 * lower24 .B w +
        8 * deg23 .S w)
        (fun w =>
        16 * layer6 2 w +
        16 * layer6 3 w) (by unfold valid6; decide +kernel)
  have bad : 532 ≤ 528 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 x2)
        (Nat.mul_le_mul_left 2 x3))
        (Nat.mul_le_mul_left 2 x4))
        (Nat.mul_le_mul_left 1 x5))
        (Nat.mul_le_mul_left 1 x6))
        (Nat.mul_le_mul_left 8 x7))
        (Nat.mul_le_mul_left 2 x8))
        (Nat.mul_le_mul_left 2 x9))
        (Nat.mul_le_mul_left 8 x10))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.mul_le_mul_left 16 x0)
        (Nat.mul_le_mul_left 16 x1)))
  exact (by decide : ¬ 532 ≤ 528) bad

end Ternary.Batara
