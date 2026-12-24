import Ternary.SpruceRun
import Ternary.LarchQuote

/-! A five-dimensional price with no hypothesis on size or rank profile. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


open Yarrow Larch

private theorem narrow {a b c t y z : Nat}
    (vol : a+2*b+4*c+8*t+16*y+32*z=486)
    (top : 6 ≤ 3*a+2*b)
    (next : 90 ≤ 15*a+14*b+6*c)
    (q : 690 ≤ 35*a+38*b+36*c+24*t)
    (b3 : a=0 → b=3 → 8 ≤ c) (b5 : a=0 → b=5 → 6 ≤ c) (b7 : a=0 → b=7 → 4 ≤ c)
    (gap : a=0 → b=3 → 52 ≤ 3*c+2*t)
    (improve : a=0 → b=3 → c=8 → 16 ≤ t) :
    110 ≤ 13*a+10*b+6*c+2*t := by
  apply Nat.le_of_not_gt
  intro e
  have cut : 121*a+82*b+36*c ≤ 618 := by omega
  have a0 : a=0 := by
    have aa : a=0 ∨ a=2 ∨ a=4 := by omega
    rcases aa with rfl|rfl|rfl
    · rfl
    · have : b=0 ∨ b=2 ∨ b=4 := by omega
      rcases this with rfl|rfl|rfl <;> omega
    · omega
  subst a
  have b0 : b=3 ∨ b=5 ∨ b=7 := by omega
  rcases b0 with rfl|rfl|rfl
  · have := b3 rfl rfl
    have := gap rfl rfl
    have : c=8 := by omega
    have := improve rfl rfl this
    omega
  · have := b5 rfl rfl; omega
  · have := b7 rfl rfl; omega

theorem basic {L : List (Box 5)} (h : Double L) :
    110 ≤ 13*C L 0+10*C L 1+6*C L 2+2*C L 3 := by
  obtain ⟨u,v,w⟩ := Yarrow.sparse h (by decide)
  exact narrow (vol5 h) (layers5 h).1 (layers5 h).2.1 (lift_three h) u v w
    (Zinc.rank_gap h) (sixteen h)

theorem payment {L : List (Box 5)} (h : Double L) :
    698 ≤ 14*L.length+13*C L 0+10*C L 1+6*C L 2+2*C L 3 := by
  have := five_exact.2 L h
  by_cases eq : L.length=41
  · have := Rowan.second_price h eq; omega
  have := basic h
  omega

def tariff (k : Nat) := [27,24,20,16,14,14].getD k 14

def tariff5 : Quote 5 :=
  ⟨tariff,698,fun L h => by
    have := payment h
    rw [sum5]
    change 698 ≤ 27*C L 0+24*C L 1+20*C L 2+16*C L 3+14*C L 4+14*C L 5
    have := size5 L
    omega⟩

end Ternary.Spruce
