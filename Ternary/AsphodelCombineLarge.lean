import Ternary.AsphodelBoundaryWindows

/-! Include the case beyond the dimension. -/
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
theorem global (h : Double L) (ht : 0<t) (g : d^4≤t^5)
    (p : d^4*haze L≤t^4*mass L) :
    4^d ≤ 66*t*mass L := by
  by_cases a : t≤d
  · exact all_windows h ⟨ht,a,g,p⟩
  have b := AsphodelBudget.split_all h t
  rw [far L (Nat.lt_of_not_ge a),Nat.mul_zero,Nat.add_zero,Nat.add_mul] at b
  have c := Nat.mul_le_mul_right (mass L) (show 1≤t from ht)
  grind

end Ternary.AsphodelCombine
