import Ternary.AsphodelRemainderPoint

/-! Compare two cutoffs through the cubic moment. -/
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
theorem cubic_tails (L : List (Box d)) (R S : Nat) :
    2*R^2*tailMass L R ≤ 4*thirdCost L S+9*R^2*tailMass L S := by
  have a := census_mono 1 1 (measured L R S)
  simp only [census_add,census_mul] at a
  have e := Nat.mul_le_mul_left (3*R^2) (all_loss L S)
  apply Nat.le_trans a
  apply Nat.add_le_add (Nat.le_refl _)
  exact Nat.le_trans e (by simp only [tailMass,Brant.tally];grind)

end Ternary.AsphodelRemainder
