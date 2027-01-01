import Ternary.AsphodelCollectDescending

/-! An inverse-linear tail for all original degrees. -/
namespace Ternary.AsphodelCollect
open Cycle Lift
set_option maxHeartbeats 16460000
set_option maxRecDepth 16466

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
open AsphodelMoment
/-- No truncation in the degree tail on the left. -/
theorem inverse_tail (h : Double L) (g : Range4 d t (mass L) (haze L)) (r : t≤R) :
    R*tailMass L R≤19008*t^2*mass L :=
  at_distance h g d R r (by have := g.pos; omega)

end Ternary.AsphodelCollect
