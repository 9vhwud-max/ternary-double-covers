import Ternary.AsphodelBoundaryInitial

/-! Count every request at this threshold. -/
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
theorem all_windows (h : Double L) (g : Range4 d t (mass L) (haze L)) :
    4^d≤66*t*mass L := by
  have a := AsphodelBudget.split_all h (195*t)
  have b := start h g
  have c := Nat.mul_le_mul_right (mass L) (show 1≤t from g.pos)
  rw [Nat.add_mul] at a
  grind

end Ternary.AsphodelBoundary
