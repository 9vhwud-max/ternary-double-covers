import Ternary.NardRatioRoof

/-! The quadratic sum of logarithmic stage costs. -/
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
theorem total (i : Nat) : price (i+1)=(6*i+23)*5+price i := by
  rw [price,price,Nat.mul_add (15*(i+1)+100) i 1,Nat.mul_succ 15 i]
  simp only [Nat.add_mul,Nat.mul_one]
  omega

theorem next (i : Nat) : factor i^5*2^price i=2^price (i+1) := by
  have a : factor i=2^(6*i+23) := by
    rw [factor,cap,show 8=2^3 by decide,←Nat.pow_add]
    exact congrArg (2^·) (show 3+(6*i+20)=6*i+23 by omega)
  rw [a,←Nat.pow_mul,←Nat.pow_add,total]

end Ternary.NardRatio
