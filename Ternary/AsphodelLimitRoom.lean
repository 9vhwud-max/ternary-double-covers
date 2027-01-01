import Ternary.AsphodelShelfEnergy

/-! The dimension and heavy-count assumptions. -/
namespace Ternary.AsphodelLimit
open Cycle Lift
set_option maxHeartbeats 15950000
set_option maxRecDepth 15956

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelFans AsphodelShelf
variable {d t M H r R q s U Y : Nat} {L : List (Box d)}
/-- The two obstacles to a given relative loss parameter. -/
structure Room (d t M H : Nat) : Prop where
  positive : 0<t
  small : t≤d
  floor : d^3≤t^4
  rare : d^5*H≤t^5*M

theorem dim (g : Room d t M H) : 0<d := Nat.lt_of_lt_of_le g.positive g.small

theorem enough (g : Room d t M H) : d^2≤t^3 := by
  have a := Nat.mul_le_mul_left (d^2) g.small
  have b := g.floor
  apply Nat.le_of_mul_le_mul_right _ g.positive
  grind

end Ternary.AsphodelLimit
