import Ternary.CitrineFullRoof

/-! The explicit cubic exponent for stock costs. -/
namespace Ternary.CitrineFull
open Cycle Lift
set_option maxHeartbeats 12740000
set_option maxRecDepth 12746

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
theorem stock (s : Nat) (v : h≤2^s) :
    ∃ d, d≤2^h*cost s ∧ Yield (2^h) (cost s*cost s) d :=
  CitrineBranch.yieldAt (every s h v) (Nat.two_pow_pos _)

theorem costEq (s : Nat) : cost s=2^((2*s+11)*(s+4)*(s+1)) := by
  have w : factor s=2^(2*s+11) := by
    rw [factor,cap,show 8=2^3 by decide,←Nat.pow_add]
    unfold scale
    exact congrArg (2^·) (show 3+(s+4+(s+4))=2*s+11 by omega)
  rw [cost,w,←Nat.pow_mul,Nat.mul_assoc,scale]

end Ternary.CitrineFull
