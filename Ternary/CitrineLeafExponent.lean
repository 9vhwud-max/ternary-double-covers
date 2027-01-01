import Ternary.CitrineWeightPrice

/-! Explicit exponent cubic in the double logarithmic scale. -/
namespace Ternary.CitrineLeaf
open Cycle Lift
set_option maxHeartbeats 12770000
set_option maxRecDepth 12776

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
open CitrineLift (capital)
def exponent (s : Nat) := 7+3*((2*s+11)*(s+4)*(s+1))

theorem power (s : Nat) : 8*capital (cost s)=2^exponent s := by
  let u := (2*s+11)*(s+4)*(s+1)
  rw [capital,CitrineFull.costEq]
  change 8*(16*(2^u*2^u)*2^u)=2^(7+3*u)
  rw [show 16=2^4 by decide,show 8=2^3 by decide]
  simp only [←Nat.pow_add]
  exact congrArg (2^·) (show 3+(4+(u+u)+u)=7+3*u by omega)

theorem error (s n : Nat) (v : n≤2^(2^s)) :
    ∃ e, Realized n (2^n+e) ∧ n*e≤2^exponent s*2^n := by
  rw [←power]
  exact CitrineWeight.price (CitrineFull.every s) (CitrineFull.positive s) v

end Ternary.CitrineLeaf
