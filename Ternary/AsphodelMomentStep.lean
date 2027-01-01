import Ternary.AsphodelMomentContract

/-! One step from actual retained third moments. -/
namespace Ternary.AsphodelMoment
open Cycle Lift
set_option maxHeartbeats 16450000
set_option maxRecDepth 16456

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelTotal AsphodelDock AsphodelSource
open AsphodelGrade AsphodelLayer AsphodelLine
open Goosefinch (scratches scratch_bound)
variable {d M H R S t P A B C : Nat} {L : List (Box d)}
open AsphodelSweep
open AsphodelBill
open AsphodelClean
open AsphodelSteady
open AsphodelMixed
open AsphodelRemainder
theorem iterate (h : Double L) (g : Range4 d t (mass L) (haze L)) (r : t≤R)
    (e : 9*R*tailMass L (9*R)≤19008*t^2*mass L) :
    R*tailMass L R≤19008*t^2*mass L :=
  reduce (Nat.lt_of_lt_of_le g.pos r) (cubic_tails L R (9*R)) (linear_third h g (by omega)) e

end Ternary.AsphodelMoment
