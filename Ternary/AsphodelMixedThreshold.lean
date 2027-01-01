import Ternary.AsphodelMixedSquare

/-! Pay a degree tail from a third moment and the discarded receipts. -/
namespace Ternary.AsphodelMixed
open Cycle Lift
set_option maxHeartbeats 16430000
set_option maxRecDepth 16436

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelTotal AsphodelDock AsphodelSource
open AsphodelGrade AsphodelLayer AsphodelLine
open Goosefinch (scratches scratch_bound)
variable {d M H R S t P A B C : Nat} {L : List (Box d)}
open AsphodelSweep
open AsphodelBill
open AsphodelClean
open AsphodelSteady
theorem cubic_payment (R A B C : Nat) (e : A≤B+C) :
    2*R^2*(test (R≤A)*A) ≤ 4*B^3+3*R^2*C := by
  by_cases p : R≤A
  · rw [yes p,Nat.one_mul]
    have a := Nat.mul_le_mul_left (R^2) p
    have b := Nat.mul_le_mul_left (R^2) e
    have c := weighted_square B R
    grind
  rw [no p,Nat.zero_mul,Nat.mul_zero]
  exact Nat.zero_le _

end Ternary.AsphodelMixed
