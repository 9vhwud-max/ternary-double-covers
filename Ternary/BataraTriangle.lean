import Ternary.LorikeetAxis

/-! Limit a triple and raise two rear prices. -/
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
theorem cut_0t_stj_14 (D : Field false) (p : Oriented D .T) :
    D.pay (frontTri) ≤ 14 := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 20 ≤ D.pay (deg23 .S) := D.base.2.2.2.2
  have x3 : 8 ≤ D.pay (lifted (projPair .A .B)) := D.pair_a
  have x4 : 9 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x5 : 9 ≤ D.pay (lower12 .T .B) := p.low12 .T .B (by decide)
  have x6 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x7 : 12 ≤ D.pay (lower12 .J .B) := p.low12 .J .B (by decide)
  have x8 : 24 ≤ D.pay (lower24 .C) := p.low24 .C (by unfold onRear; decide)
  have x9 : 15 ≤ D.pay (frontTri) := by omega
  have row :
      2 * D.pay (deg23 .S) +
      1 * D.pay (lifted (projPair .A .B)) +
      1 * D.pay (lower12 .T .A) +
      1 * D.pay (lower12 .T .B) +
      1 * D.pay (lower12 .J .A) +
      1 * D.pay (lower12 .J .B) +
      1 * D.pay (lower24 .C) +
      2 * D.pay (frontTri) ≤
      5 * D.pay (layer6 2) +
      4 * D.pay (layer6 3) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        2 * deg23 .S w +
        1 * lifted (projPair .A .B) w +
        1 * lower12 .T .A w +
        1 * lower12 .T .B w +
        1 * lower12 .J .A w +
        1 * lower12 .J .B w +
        1 * lower24 .C w +
        2 * frontTri w)
        (fun w =>
        5 * layer6 2 w +
        4 * layer6 3 w) (by unfold valid6; decide +kernel)
  have bad : 144 ≤ 143 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 x2)
        (Nat.mul_le_mul_left 1 x3))
        (Nat.mul_le_mul_left 1 x4))
        (Nat.mul_le_mul_left 1 x5))
        (Nat.mul_le_mul_left 1 x6))
        (Nat.mul_le_mul_left 1 x7))
        (Nat.mul_le_mul_left 1 x8))
        (Nat.mul_le_mul_left 2 x9))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.mul_le_mul_left 5 x0)
        (Nat.mul_le_mul_left 4 x1)))
  exact (by decide : ¬ 144 ≤ 143) bad

set_option synthInstance.maxSize 8192 in
theorem cut_0t_ac_15 (D : Field false) (p : Oriented D .T) :
    15 ≤ D.pay (lower14 .C) := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x1 : 20 ≤ D.pay (deg23 .S) := D.base.2.2.2.2
  have x2 : 81 ≤ D.pay (lower81 .C) := p.low81 .C
  have x3 : D.pay (lower14 .C) ≤ 14 := by omega
  have row :
      1 * D.pay (deg23 .S) +
      3 * D.pay (lower81 .C) ≤
      1 * D.pay (layer6 3) +
      17 * D.pay (lower14 .C) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        1 * deg23 .S w +
        3 * lower81 .C w)
        (fun w =>
        1 * layer6 3 w +
        17 * lower14 .C w) (by unfold valid6; decide +kernel)
  have bad : 263 ≤ 260 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.mul_le_mul_left 1 x1)
        (Nat.mul_le_mul_left 3 x2))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.mul_le_mul_left 1 x0)
        (Nat.mul_le_mul_left 17 x3)))
  exact (by decide : ¬ 263 ≤ 260) bad

set_option synthInstance.maxSize 8192 in
theorem cut_0t_ka_10 (D : Field false) (p : Oriented D .T) :
    10 ≤ D.pay (deg23 .A) := by
  apply Classical.byContradiction
  intro no
  have x0 : D.pay (layer6 2) ≤ 11 := Nat.le_of_eq D.base.1
  have x1 : D.pay (layer6 3) ≤ 22 := Nat.le_of_eq D.base.2.1
  have x2 : 79 ≤ D.pay (front82) := p.forced
  have x3 : 8 ≤ D.pay (lifted (projPair .A .B)) := D.pair_a
  have x4 : 9 ≤ D.pay (lower12 .T .A) := p.low12 .T .A (by decide)
  have x5 : 3 ≤ D.pay (deg6 .J 2) := p.low3 .J
  have x6 : 12 ≤ D.pay (lower12 .J .A) := p.low12 .J .A (by decide)
  have x7 : 24 ≤ D.pay (lower24 .A) := p.low24 .A (by unfold onRear; decide)
  have x8 : 81 ≤ D.pay (lower81 .B) := p.low81 .B
  have x9 : 15 ≤ D.pay (lower14 .C) := cut_0t_ac_15 D p
  have x10 : D.pay (frontTri) ≤ 14 := cut_0t_stj_14 D p
  have x11 : D.pay (deg23 .A) ≤ 9 := by omega
  have row :
      11 * D.pay (front82) +
      1 * D.pay (lifted (projPair .A .B)) +
      6 * D.pay (lower12 .T .A) +
      10 * D.pay (deg6 .J 2) +
      1 * D.pay (lower12 .J .A) +
      16 * D.pay (lower24 .A) +
      2 * D.pay (lower81 .B) +
      11 * D.pay (lower14 .C) ≤
      44 * D.pay (layer6 2) +
      34 * D.pay (layer6 3) +
      10 * D.pay (frontTri) +
      34 * D.pay (deg23 .A) := by
    simpa only [Field.pay, total_scale, total_plus] using
      D.compare (fun w =>
        11 * front82 w +
        1 * lifted (projPair .A .B) w +
        6 * lower12 .T .A w +
        10 * deg6 .J 2 w +
        1 * lower12 .J .A w +
        16 * lower24 .A w +
        2 * lower81 .B w +
        11 * lower14 .C w)
        (fun w =>
        44 * layer6 2 w +
        34 * layer6 3 w +
        10 * frontTri w +
        34 * deg23 .A w) (by unfold valid6; decide +kernel)
  have bad : 1684 ≤ 1678 :=
    Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 x2)
        (Nat.mul_le_mul_left 1 x3))
        (Nat.mul_le_mul_left 6 x4))
        (Nat.mul_le_mul_left 10 x5))
        (Nat.mul_le_mul_left 1 x6))
        (Nat.mul_le_mul_left 16 x7))
        (Nat.mul_le_mul_left 2 x8))
        (Nat.mul_le_mul_left 11 x9))
      (Nat.le_trans row
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 x0)
        (Nat.mul_le_mul_left 34 x1))
        (Nat.mul_le_mul_left 10 x10))
        (Nat.mul_le_mul_left 34 x11)))
  exact (by decide : ¬ 1684 ≤ 1678) bad

end Ternary.Batara
