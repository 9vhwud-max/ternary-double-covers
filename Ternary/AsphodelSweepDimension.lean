import Ternary.AsphodelSourceTrace

/-! A fourth-power heavy assumption and the auxiliary dimension bound. -/
namespace Ternary.AsphodelSweep
open Cycle Lift
set_option maxHeartbeats 16390000
set_option maxRecDepth 16396

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelTotal AsphodelDock AsphodelSource
open AsphodelGrade AsphodelLayer AsphodelLine
open Goosefinch (scratches scratch_bound)
variable {d M H R S t P A B C : Nat} {L : List (Box d)}
/-- Four powers of the loss suffice for the heavy term. -/
structure Range4 (d t M H : Nat) : Prop where
  pos : 0<t
  small : t≤d
  floor : d^4≤t^5
  wet : d^4*H≤t^4*M

theorem dimsq (g : Range4 d t M H) : d≤t^2 := by
  have a := Nat.mul_le_mul_left d (Nat.pow_le_pow_left g.small 3)
  have b := g.floor
  apply Nat.le_of_mul_le_mul_right _ (show 0<t^3 from Nat.pow_pos g.pos)
  grind

end Ternary.AsphodelSweep
