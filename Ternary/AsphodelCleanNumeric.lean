import Ternary.AsphodelBillHeavy

/-! An integer trace estimate. -/
namespace Ternary.AsphodelClean
open Cycle Lift
set_option maxHeartbeats 16410000
set_option maxRecDepth 16416

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelTotal AsphodelDock AsphodelSource
open AsphodelGrade AsphodelLayer AsphodelLine
open Goosefinch (scratches scratch_bound)
variable {d M H R S t P A B C : Nat} {L : List (Box d)}
open AsphodelSweep
open AsphodelBill
theorem scalar (g : Range4 d t M H) (r : t≤R)
    (e : 2*P^2 ≤ d^2*M*(4*(31*R*d^2*M+2064*R^2*d^2*H))) :
    P≤65*(R*t^2*M) := by
  have a := first_term g r
  have b := second_term g R
  have c : P^2 ≤ (65*(R*t^2*M))^2 := by
    have p := Nat.zero_le ((R*t^2*M)^2)
    grind
  apply Nat.le_of_not_gt
  intro h
  have u := Nat.pow_le_pow_left (show 65*(R*t^2*M)+1≤P from h) 2
  grind

end Ternary.AsphodelClean
