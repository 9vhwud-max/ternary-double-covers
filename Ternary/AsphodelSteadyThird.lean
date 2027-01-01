import Ternary.AsphodelSteadyAll

/-! A linear-in-cutoff bound for the third moment. -/
namespace Ternary.AsphodelSteady
open Cycle Lift
set_option maxHeartbeats 16420000
set_option maxRecDepth 16426

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelTotal AsphodelDock AsphodelSource
open AsphodelGrade AsphodelLayer AsphodelLine
open Goosefinch (scratches scratch_bound)
variable {d M H R S t P A B C : Nat} {L : List (Box d)}
open AsphodelSweep
open AsphodelBill
open AsphodelClean
/-- Selected third moments grow at most linearly in the receipt cutoff. -/
theorem linear_third (h : Double L) (g : Range4 d t (mass L) (haze L)) (r : t≤R) :
    thirdCost L R ≤ 528*R*t^2*mass L := by
  have a := three_traces h g r
  have b := Nat.mul_le_mul_left R (pair_price h g)
  have c := third_bound h R
  grind

end Ternary.AsphodelSteady
