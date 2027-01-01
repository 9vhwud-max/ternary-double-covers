import Ternary.AsphodelSteadyThird

/-! A quadratic difference with a linear weight. -/
namespace Ternary.AsphodelMixed
open Cycle Lift
set_option maxHeartbeats 16430000
set_option maxRecDepth 16436

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelTotal AsphodelDock AsphodelSource
open AsphodelGrade AsphodelLayer AsphodelLine
open Goosefinch (scratches scratch_bound)
variable {d M H R S t P A B C : Nat} {L : List (Box d)}
open AsphodelSweep
open AsphodelBill
open AsphodelClean
open AsphodelSteady
theorem weighted_square (B R : Nat) : 3*R^2*B ≤ 4*B^3+R^3 := by
  have a := Nat.mul_le_mul_left (B+R) (sq_amgm (2*B) R)
  grind

end Ternary.AsphodelMixed
