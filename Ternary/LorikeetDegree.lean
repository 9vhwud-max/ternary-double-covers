import Ternary.LorikeetAway

/-! Integral degree bounds for lines along the common centre. -/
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
theorem cut_0c_ac_11 (D : Field false) (p : Oriented D .C) :
    11 ≤ D.pay (lower14 .C) := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 82 ≤ D.pay (front82) := p.forced
  have x3 : 8 ≤ D.pay (lifted (projPair .A .B)) := D.pair_a
  have x4 : 12 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x5 : 12 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x6 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x7 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x8 : 81 ≤ D.pay (lower81 .A) := p.low81 .A
  have x9 : 81 ≤ D.pay (lower81 .B) := p.low81 .B
  have x10 : 57 ≤ D.pay (lower81 .C) := p.low81 .C
  have x11 : D.pay (lower14 .C) ≤ 10 := by omega
  have row :
      13 * D.pay (front82) +
      7 * D.pay (lifted (projPair .A .B)) +
      5 * D.pay (lower12 .T .A) +
      5 * D.pay (lower12 .T .B) +
      5 * D.pay (lower12 .J .A) +
      5 * D.pay (lower12 .J .B) +
      1 * D.pay (lower81 .A) +
      1 * D.pay (lower81 .B) +
      23 * D.pay (lower81 .C) ≤
      49 * D.pay (layer6 2) +
      52 * D.pay (layer6 3) +
      115 * D.pay (lower14 .C) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        13 * front82 w +
        7 * lifted (projPair .A .B) w +
        5 * lower12 .T .A w +
        5 * lower12 .T .B w +
        5 * lower12 .J .A w +
        5 * lower12 .J .B w +
        1 * lower81 .A w +
        1 * lower81 .B w +
        23 * lower81 .C w)
        (fun w =>
        49 * layer6 2 w +
        52 * layer6 3 w +
        115 * lower14 .C w) (by unfold valid6; decide +kernel)
  have bad : 2835 ≤ 2833 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 x2)
        (Nat.mul_le_mul_left 7 x3))
        (Nat.mul_le_mul_left 5 x4))
        (Nat.mul_le_mul_left 5 x5))
        (Nat.mul_le_mul_left 5 x6))
        (Nat.mul_le_mul_left 5 x7))
        (Nat.mul_le_mul_left 1 x8))
        (Nat.mul_le_mul_left 1 x9))
        (Nat.mul_le_mul_left 23 x10))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 49 x0)
        (Nat.mul_le_mul_left 52 x1))
        (Nat.mul_le_mul_left 115 x11)))
  exact (by decide : ¬ 2835 ≤ 2833) bad

set_option synthInstance.maxSize 8192 in
theorem cut_0c_ab_14 (D : Field false) (p : Oriented D .C) :
    D.pay (lower14 .B) ≤ 14 := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 3 ≤ D.pay (deg6 .S 2) := D.base.2.2.1
  have x3 : 82 ≤ D.pay (front82) := p.forced
  have x4 : 3 ≤ D.pay (deg6 .T 2) := p.low3 .T
  have x5 : 12 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x6 : 12 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x7 : 9 ≤ D.pay (lower12 .T .C) := p.low12 .T .C (by decide)
  have x8 : 3 ≤ D.pay (deg6 .J 2) := p.low3 .J
  have x9 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x10 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x11 : 9 ≤ D.pay (lower12 .J .C) := p.low12 .J .C (by decide)
  have x12 : 81 ≤ D.pay (lower81 .A) := p.low81 .A
  have x13 : 11 ≤ D.pay (lower14 .C) := cut_0c_ac_11 D p
  have x14 : 15 ≤ D.pay (lower14 .B) := by omega
  have row :
      24 * D.pay (deg6 .S 2) +
      56 * D.pay (front82) +
      22 * D.pay (deg6 .T 2) +
      13 * D.pay (lower12 .T .A) +
      15 * D.pay (lower12 .T .B) +
      15 * D.pay (lower12 .T .C) +
      22 * D.pay (deg6 .J 2) +
      13 * D.pay (lower12 .J .A) +
      15 * D.pay (lower12 .J .B) +
      15 * D.pay (lower12 .J .C) +
      10 * D.pay (lower81 .A) +
      52 * D.pay (lower14 .C) +
      52 * D.pay (lower14 .B) ≤
      270 * D.pay (layer6 2) +
      224 * D.pay (layer6 3) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        24 * deg6 .S 2 w +
        56 * front82 w +
        22 * deg6 .T 2 w +
        13 * lower12 .T .A w +
        15 * lower12 .T .B w +
        15 * lower12 .T .C w +
        22 * deg6 .J 2 w +
        13 * lower12 .J .A w +
        15 * lower12 .J .B w +
        15 * lower12 .J .C w +
        10 * lower81 .A w +
        52 * lower14 .C w +
        52 * lower14 .B w)
        (fun w =>
        270 * layer6 2 w +
        224 * layer6 3 w) (by unfold valid6; decide +kernel)
  have bad : 7900 ≤ 7898 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 x2)
        (Nat.mul_le_mul_left 56 x3))
        (Nat.mul_le_mul_left 22 x4))
        (Nat.mul_le_mul_left 13 x5))
        (Nat.mul_le_mul_left 15 x6))
        (Nat.mul_le_mul_left 15 x7))
        (Nat.mul_le_mul_left 22 x8))
        (Nat.mul_le_mul_left 13 x9))
        (Nat.mul_le_mul_left 15 x10))
        (Nat.mul_le_mul_left 15 x11))
        (Nat.mul_le_mul_left 10 x12))
        (Nat.mul_le_mul_left 52 x13))
        (Nat.mul_le_mul_left 52 x14))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.mul_le_mul_left 270 x0)
        (Nat.mul_le_mul_left 224 x1)))
  exact (by decide : ¬ 7900 ≤ 7898) bad

set_option synthInstance.maxSize 8192 in
theorem cut_0c_kc_6 (D : Field false) (p : Oriented D .C) :
    6 ≤ D.pay (deg23 .C) := by
  apply Classical.byContradiction
  intro no
  have x0 : 11 ≤ D.pay (lower14 .C) := cut_0c_ac_11 D p
  have x1 : D.pay (deg23 .C) ≤ 5 := by omega
  have row :
      1 * D.pay (lower14 .C) ≤
      2 * D.pay (deg23 .C) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        1 * lower14 .C w)
        (fun w =>
        2 * deg23 .C w) (by unfold valid6; decide +kernel)
  have bad : 11 ≤ 10 :=
    Nat.le_trans
      (Nat.mul_le_mul_left 1 x0)
      (Nat.le_trans row
        (Nat.mul_le_mul_left 2 x1))
  exact (by decide : ¬ 11 ≤ 10) bad

end Ternary.Lorikeet
