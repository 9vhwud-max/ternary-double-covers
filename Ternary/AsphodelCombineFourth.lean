import Ternary.AsphodelCombineLarge

/-! The fourth-power heavy estimate on the actual box count. -/
namespace Ternary.AsphodelCombine
open Cycle Lift
set_option maxHeartbeats 16480000
set_option maxRecDepth 16486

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
theorem fourth (h : Double L) (ht : 0<t) (g : d^4≤t^5)
    (p : d^4*haze L≤t^4*mass L) :
    2^d ≤ 66*t*L.length := by
  have a := global h ht g p
  rw [show mass L=2^d*L.length from pure_count L,
    show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at a
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^d from Nat.pow_pos (by decide))
  grind

end Ternary.AsphodelCombine
