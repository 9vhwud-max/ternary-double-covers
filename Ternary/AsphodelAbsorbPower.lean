import Ternary.AsphodelCombineFourth

/-! Clear the fifth power of the gain. -/
namespace Ternary.AsphodelAbsorb
open Cycle Lift
set_option maxHeartbeats 16490000
set_option maxRecDepth 16496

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
open AsphodelBoundary
open AsphodelCombine
variable {q : Nat}
theorem clear (hq : 0<q) (e : q^5≤d) (a : d≤q*t) :
    d^4≤t^5 := by
  have p := Nat.mul_le_mul_right (d^4) e
  have b := Nat.pow_le_pow_left a 5
  apply Nat.le_of_mul_le_mul_left _ (show 0<q^5 from Nat.pow_pos hq)
  grind

end Ternary.AsphodelAbsorb
