import Ternary.AsphodelBillOrdinary

/-! The term quadratic in the cutoff. -/
namespace Ternary.AsphodelBill
open Cycle Lift
set_option maxHeartbeats 16400000
set_option maxRecDepth 16406

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelTotal AsphodelDock AsphodelSource
open AsphodelGrade AsphodelLayer AsphodelLine
open Goosefinch (scratches scratch_bound)
variable {d M H R S t P A B C : Nat} {L : List (Box d)}
open AsphodelSweep
theorem second_term (g : Range4 d t M H) (R : Nat) :
    d^2*M*(R^2*d^2*H) ≤ (R*t^2*M)^2 := by
  have a := Nat.mul_le_mul_left (R^2*M) g.wet
  grind

end Ternary.AsphodelBill
