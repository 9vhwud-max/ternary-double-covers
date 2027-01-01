import Ternary.AsphodelSweepDimension

/-! Pay for all the failed source pairs. -/
namespace Ternary.AsphodelSweep
open Cycle Lift
set_option maxHeartbeats 16390000
set_option maxRecDepth 16396

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelTotal AsphodelDock AsphodelSource
open AsphodelGrade AsphodelLayer AsphodelLine
open Goosefinch (scratches scratch_bound)
variable {d M H R S t P A B C : Nat} {L : List (Box d)}
theorem heavy (g : Range4 d t M H) : d^2*H ≤ t^2*M := by
  have a := Nat.mul_le_mul_right (t^2*M) (Nat.pow_le_pow_left g.small 2)
  have b := g.wet
  apply Nat.le_of_mul_le_mul_left _ (show 0<d^2 from
    Nat.pow_pos (Nat.lt_of_lt_of_le g.pos g.small))
  grind

theorem pair_price (h : Double L) (g : Range4 d t (mass L) (haze L)) :
    scratches L≤23*t^2*mass L := by
  have a := Nat.mul_le_mul_right (mass L) (dimsq g)
  have b := heavy g
  have c := scratch_bound h
  grind

end Ternary.AsphodelSweep
