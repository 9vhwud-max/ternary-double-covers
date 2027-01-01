import Ternary.AsphodelCollectAll

/-! Select one initial threshold for the original degree. -/
namespace Ternary.AsphodelBoundary
open Cycle Lift
set_option maxHeartbeats 16470000
set_option maxRecDepth 16476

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
open AsphodelCollect
theorem start (h : Double L) (g : Range4 d t (mass L) (haze L)) :
    390*tailMass L (195*t)≤38016*t*mass L := by
  have a := inverse_tail h g (show t≤195*t by omega)
  apply Nat.le_of_mul_le_mul_left _ g.pos
  grind

end Ternary.AsphodelBoundary
