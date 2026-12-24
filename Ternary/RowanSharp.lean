import Ternary.RowanNine

/-! A second price adapted to the uniform matching cases in the next dimension. -/
namespace Ternary.Rowan
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


set_option maxHeartbeats 9000000

private theorem tariff_cut {a b c t y z : Nat}
    (vol : a+2*b+4*c+8*t+16*y+32*z=486)
    (p : 6 ≤ 3*a+2*b)
    (layer : 90 ≤ 15*a+14*b+6*c)
    (column : 126 ≤ 9*a+14*b+8*c)
    (three : a=0 → b=3 → 14 ≤ c)
    (five : a=0 → b=5 → 11 ≤ c)
    (seven : a=0 → b=7 → 6 ≤ c)
    (gap : a=0 → b=3 → 52 ≤ 3*c+2*t)
    (fee : 690 ≤ 35*a+38*b+36*c+24*t) :
    124 ≤ 13*a+10*b+6*c+2*t := by
  apply Nat.le_of_not_gt
  intro low
  have cut : 121*a+82*b+36*c ≤ 786 := by omega
  have small : a=0 ∨ a=2 := by omega
  rcases small with rfl|rfl
  · have cases : b=3 ∨ b=5 ∨ b=7 ∨ b=9 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · have := three rfl rfl
      have := gap rfl rfl
      have : c=14 := by omega
      omega
    · have := five rfl rfl; omega
    · have := seven rfl rfl; omega
    · omega
  · have cases : b=0 ∨ b=2 := by omega
    rcases cases with rfl|rfl <;> omega

theorem second_price {L : List (Box 5)} (h : Double L) (m : L.length = 41) :
    124 ≤ 13*C L 0 + 10*C L 1 + 6*C L 2 + 2*C L 3 :=
  tariff_cut (vol5 h) (Yarrow.layers5 h).1 (Yarrow.layers5 h).2.1
    (anchor h m) (fourteen h m) (at_five h m) (at_seven h m)
    (Zinc.rank_gap h) (Yarrow.lift_three h)

end Ternary.Rowan
