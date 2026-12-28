import Ternary.BataraRear

/-! First exchange of the two front degrees. -/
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
theorem cut_0t_dt_17 (D : Field false) (p : Oriented D .T) :
    17 ≤ D.pay (deg23 .T) := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 79 ≤ D.pay (front82) := p.forced
  have x3 : 9 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x4 : 9 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x5 : 9 ≤ D.pay (lower12 .T .C) := p.low12 .T .C (by decide)
  have x6 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x7 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x8 : 3 ≤ D.pay (deg6 .A 2) := p.low3 .A
  have x9 : 3 ≤ D.pay (deg6 .B 2) := p.low3 .B
  have x10 : 15 ≤ D.pay (lower14 .C) := cut_0t_ac_15 D p
  have x11 : D.pay (deg23 .T) ≤ 16 := by omega
  have row :
      4 * D.pay (front82) +
      3 * D.pay (lower12 .T .A) +
      3 * D.pay (lower12 .T .B) +
      2 * D.pay (lower12 .T .C) +
      1 * D.pay (lower12 .J .A) +
      1 * D.pay (lower12 .J .B) +
      3 * D.pay (deg6 .A 2) +
      3 * D.pay (deg6 .B 2) +
      2 * D.pay (lower14 .C) ≤
      14 * D.pay (layer6 2) +
      8 * D.pay (layer6 3) +
      8 * D.pay (deg23 .T) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        4 * front82 w +
        3 * lower12 .T .A w +
        3 * lower12 .T .B w +
        2 * lower12 .T .C w +
        1 * lower12 .J .A w +
        1 * lower12 .J .B w +
        3 * deg6 .A 2 w +
        3 * deg6 .B 2 w +
        2 * lower14 .C w)
        (fun w =>
        14 * layer6 2 w +
        8 * layer6 3 w +
        8 * deg23 .T w) (by unfold valid6; decide +kernel)
  have bad : 460 ≤ 458 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 x2)
        (Nat.mul_le_mul_left 3 x3))
        (Nat.mul_le_mul_left 3 x4))
        (Nat.mul_le_mul_left 2 x5))
        (Nat.mul_le_mul_left 1 x6))
        (Nat.mul_le_mul_left 1 x7))
        (Nat.mul_le_mul_left 3 x8))
        (Nat.mul_le_mul_left 3 x9))
        (Nat.mul_le_mul_left 2 x10))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 x0)
        (Nat.mul_le_mul_left 8 x1))
        (Nat.mul_le_mul_left 8 x11)))
  exact (by decide : ¬ 460 ≤ 458) bad

set_option synthInstance.maxSize 8192 in
theorem cut_0t_S_21 (D : Field false) (p : Oriented D .T) :
    D.pay (deg23 .S) ≤ 21 := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : D.pay (deg6 .S 2) ≤ 6 := D.base.2.2.2.1
  have x3 : 9 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x4 : 9 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x5 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x6 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x7 : 12 ≤ D.pay (lower12 .J .C) := p.low12 .J .C (by decide)
  have x8 : 81 ≤ D.pay (lower81 .A) := p.low81 .A
  have x9 : 81 ≤ D.pay (lower81 .B) := p.low81 .B
  have x10 : 33 ≤ D.pay (lower33 .C) := p.low33 .C (by unfold onRear; decide)
  have x11 : 17 ≤ D.pay (deg23 .T) := cut_0t_dt_17 D p
  have x12 : 22 ≤ D.pay (deg23 .S) := by omega
  have row :
      6 * D.pay (lower12 .T .A) +
      6 * D.pay (lower12 .T .B) +
      15 * D.pay (lower12 .J .A) +
      15 * D.pay (lower12 .J .B) +
      9 * D.pay (lower12 .J .C) +
      3 * D.pay (lower81 .A) +
      3 * D.pay (lower81 .B) +
      10 * D.pay (lower33 .C) +
      36 * D.pay (deg23 .T) +
      60 * D.pay (deg23 .S) ≤
      108 * D.pay (layer6 2) +
      96 * D.pay (layer6 3) +
      1 * D.pay (deg6 .S 2) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        6 * lower12 .T .A w +
        6 * lower12 .T .B w +
        15 * lower12 .J .A w +
        15 * lower12 .J .B w +
        9 * lower12 .J .C w +
        3 * lower81 .A w +
        3 * lower81 .B w +
        10 * lower33 .C w +
        36 * deg23 .T w +
        60 * deg23 .S w)
        (fun w =>
        108 * layer6 2 w +
        96 * layer6 3 w +
        1 * deg6 .S 2 w) (by unfold valid6; decide +kernel)
  have bad : 3324 ≤ 3306 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 x3)
        (Nat.mul_le_mul_left 6 x4))
        (Nat.mul_le_mul_left 15 x5))
        (Nat.mul_le_mul_left 15 x6))
        (Nat.mul_le_mul_left 9 x7))
        (Nat.mul_le_mul_left 3 x8))
        (Nat.mul_le_mul_left 3 x9))
        (Nat.mul_le_mul_left 10 x10))
        (Nat.mul_le_mul_left 36 x11))
        (Nat.mul_le_mul_left 60 x12))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 108 x0)
        (Nat.mul_le_mul_left 96 x1))
        (Nat.mul_le_mul_left 1 x2)))
  exact (by decide : ¬ 3324 ≤ 3306) bad

end Ternary.Batara
