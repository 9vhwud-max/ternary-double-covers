import Ternary.NardResultMixed

/-! The explicit quadratic exponent in the upper rate. -/
namespace Ternary.NardAmplify
open Cycle Lift
set_option maxHeartbeats 13700000
set_option maxRecDepth 13706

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
open NardRatio (roof price)
def exponent (s : Nat) := 7+3*((15*s+115)*(s+1))

theorem power (s : Nat) : 8*capital (2^price (s+1))=2^exponent s := by
  have h : price (s+1)=(15*s+115)*(s+1) := by
    rw [price,Nat.mul_succ 15 s,Nat.add_assoc]
  let u := (15*s+115)*(s+1)
  rw [capital,h]
  change 8*(16*(2^u*2^u)*2^u)=2^(7+3*u)
  rw [show 16=2^4 by decide,show 8=2^3 by decide]
  simp only [←Nat.pow_add]
  exact congrArg (2^·) (show 3+(4+(u+u)+u)=7+3*u by omega)

theorem error (s n : Nat) (v : n≤2^(2^s)) :
    ∃ e, Realized n (2^n+e) ∧ n*e≤2^exponent s*2^n := by
  rw [←power]
  exact CitrineWeight.price (NardResult.every s) (Nat.two_pow_pos _) v

end Ternary.NardAmplify
