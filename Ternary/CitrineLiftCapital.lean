import Ternary.CitrineFullCost

/-! Charging one doubling to one previous scale. -/
namespace Ternary.CitrineLift
open Cycle Lift
set_option maxHeartbeats 12750000
set_option maxRecDepth 12756

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidDeep (Meter goes Rise Sync)
open BraidPlan (Via)
open BraidSupply (connect)
open MyrrhBloom (Gate)
variable {k F G A B m n i j t d a b u v w g : Nat} {X Y : Family}
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
variable {d' a' b' : Nat} {l l' r r' : Y.board.Key}
open CitrineRange (Limit Rule Read limit stationary changes)
open ReefPair (Coloring)
open BraidKeys (Mean)
open ReefNumber (Yield)
variable {J H L M R D N h s : Nat}
open CitrineBranch (Supply moreRoom)
open CitrineCarry (scale cap factor)
open CitrineRead (Reach)
open CitrineStart (roof stages)
open ReefNotice (Target)
variable {e U C : Nat}
open CitrineFull (cost)
def capital (J : Nat) := 16*(J*J)*J

theorem positive (h : 0<J) : 0<capital J :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos h h)) h

theorem bill (p : d≤2^(h+1)*J) :
    4*2*(J*J)*d≤capital J*2^h := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ p)
  rw [capital,Nat.pow_succ,show 16=4*2*2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

end Ternary.CitrineLift
