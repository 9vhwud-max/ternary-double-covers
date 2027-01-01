import Ternary.AsphodelCleanTrace

/-! Sum all source letters. -/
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
theorem three_traces (h : Double L) (g : Range4 d t (mass L) (haze L)) (r : t≤R) :
    sum3 (traceSum L R) ≤ 195*(R*t^2*mass L) := by
  have a := one_trace h g r 0
  have b := one_trace h g r 1
  have c := one_trace h g r 2
  unfold sum3
  omega

end Ternary.AsphodelSteady
