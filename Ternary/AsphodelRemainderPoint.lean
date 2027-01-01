import Ternary.AsphodelMixedThreshold

/-! The cubic payment on every window. -/
namespace Ternary.AsphodelRemainder
open Cycle Lift
set_option maxHeartbeats 16440000
set_option maxRecDepth 16446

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
theorem measured (L : List (Box d)) (R S : Nat) (v : Window d) :
    2*R^2*tall L R v ≤ 4*(loadR L S v)^3+3*R^2*chargeLoss L S v :=
  cubic_payment _ _ _ _ (all_slots L S v)

end Ternary.AsphodelRemainder
