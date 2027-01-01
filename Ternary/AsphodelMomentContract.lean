import Ternary.AsphodelRemainderTails

/-! The numerical ninefold contraction. -/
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
theorem reduce (p : 0<R)
    (h : 2*R^2*A≤4*P+9*R^2*B) (c : P≤528*(9*R)*t^2*M)
    (e : 9*R*B≤19008*t^2*M) :
    R*A≤19008*t^2*M := by
  have b := Nat.mul_le_mul_left R e
  apply Nat.le_of_mul_le_mul_left _ p
  grind

end Ternary.AsphodelMoment
