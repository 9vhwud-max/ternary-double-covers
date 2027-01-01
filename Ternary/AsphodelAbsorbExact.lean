import Ternary.AsphodelAbsorbPower

/-! The comparison for an unrounded loss parameter. -/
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
theorem precise (h : Double L) (hq : 0<q) (e : q^5≤d) (b : q^4*haze L≤mass L)
    (ht : 0<t) (a : d≤q*t) :
    2^d≤66*t*L.length := by
  apply fourth h ht (clear hq e a)
  have p := Nat.mul_le_mul_right (haze L) (Nat.pow_le_pow_left a 4)
  have c := Nat.mul_le_mul_left (t^4) b
  grind

end Ternary.AsphodelAbsorb
