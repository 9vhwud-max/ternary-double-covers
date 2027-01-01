import Ternary.AsphodelCleanNumeric

/-! Bound one of the three actual traces. -/
namespace Ternary.AsphodelClean
open Cycle Lift
set_option maxHeartbeats 16410000
set_option maxRecDepth 16416

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelTotal AsphodelDock AsphodelSource
open AsphodelGrade AsphodelLayer AsphodelLine
open Goosefinch (scratches scratch_bound)
variable {d M H R S t P A B C : Nat} {L : List (Box d)}
open AsphodelSweep
open AsphodelBill
theorem one_trace (h : Double L) (g : Range4 d t (mass L) (haze L)) (r : t≤R) (a : Ink) :
    traceSum L R a ≤ 65*(R*t^2*mass L) :=
  scalar g r (trace_square h (Nat.lt_of_lt_of_le g.pos r) a)

end Ternary.AsphodelClean
