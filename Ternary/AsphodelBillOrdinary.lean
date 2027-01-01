import Ternary.AsphodelSweepPairs

/-! The term linear in the cutoff. -/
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
theorem first_term (g : Range4 d t M H) (r : t≤R) :
    d^2*M*(R*d^2*M) ≤ (R*t^2*M)^2 := by
  have a := Nat.mul_le_mul_right (t^4) r
  have p : d^4≤R*t^4 := by have b := g.floor; grind
  have e := Nat.mul_le_mul_left (R*M^2) p
  grind

end Ternary.AsphodelBill
