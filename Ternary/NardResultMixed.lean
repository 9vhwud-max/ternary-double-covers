import Ternary.NardResultSchedule

/-! Actual mixed covers meeting both rate inequalities. -/
namespace Ternary.NardResult
open Cycle Lift
set_option maxHeartbeats 13690000
set_option maxRecDepth 13696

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
theorem every (s : Nat) : Reach (2^s) (2^price (s+1)) := by
  intro t u
  exact schedule (s+1) t (Nat.le_trans u (high s))

theorem yieldAt (s : Nat) (v : h≤2^s) :
    ∃ d, d≤2^h*2^price (s+1) ∧ Yield (2^h) (2^price (s+1)*2^price (s+1)) d :=
  CitrineBranch.yieldAt (every s h v) (Nat.two_pow_pos _)

end Ternary.NardResult
