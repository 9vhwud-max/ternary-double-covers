import Ternary.AsphodelAbsorbExact

/-! An explicit fourth-power heavy tradeoff. -/
namespace Ternary.AsphodelSummed
open Cycle Lift
set_option maxHeartbeats 16500000
set_option maxRecDepth 16506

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
open AsphodelAbsorb
/-- A fourth power on the heavy fraction until the fifth root of the dimension. -/
theorem saving (h : Double L) (hq : 0<q) (e : q^5≤d) (b : q^4*haze L≤mass L) :
    q*2^d ≤ 132*d*L.length := by
  have f := Nat.pow_le_pow_right hq (by decide : 1≤5)
  rw [Nat.pow_one] at f
  obtain ⟨a,c⟩ := AsphodelLose.bracket d q hq (Nat.le_trans f e)
  have u := precise h hq e b (show 0<AsphodelLose.raise d q from Nat.succ_pos _) a
  have p := Nat.mul_le_mul_left q u
  have g := Nat.mul_le_mul_right L.length c
  grind

end Ternary.AsphodelSummed
