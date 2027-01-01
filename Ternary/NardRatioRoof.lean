import Ternary.NardWindowCopies

/-! The doubling stages now need only five steps per scale. -/
namespace Ternary.NardRatio
open Cycle Lift
set_option maxHeartbeats 13680000
set_option maxRecDepth 13686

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
open CitrineRead (Reach)
open CitrineLift (capital)
open NardSaved (span)
open NardCache (width)
open NardSteps (cap factor)
def roof (i : Nat) := 5*(2^i-1)
def price (i : Nat) := (15*i+100)*i

theorem payment (i : Nat) : 5*2^i=roof i+5 := by
  unfold roof
  rw [←Nat.mul_succ]
  exact congrArg (5 * ·) (Nat.sub_add_cancel (Nat.two_pow_pos i)).symm

theorem increase (i : Nat) : roof (i+1)=roof i+5*2^i := by
  have v := Nat.two_pow_pos i
  rw [roof,roof,Nat.pow_succ,←Nat.mul_add]
  exact congrArg (5 * ·) (show 2^i*2-1=2^i-1+2^i by omega)

end Ternary.NardRatio
