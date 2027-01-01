import Ternary.NardAmplifyBound

/-! Exact double covers in every dimension with the new rate. -/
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
theorem near (s n : Nat) (v : n≤2^(2^s)) :
    ∃ L : List (Box n), Double L ∧ 2^n≤L.length ∧
      n*(L.length-2^n)≤2^(7+3*((15*s+115)*(s+1)))*2^n := by
  obtain ⟨e,⟨L,h,z⟩,w⟩ := error s n v
  refine ⟨L,h,?_,?_⟩
  · rw [z]; exact Nat.le_add_right _ _
  rw [z,Nat.add_sub_cancel_left]
  exact w

end Ternary.NardAmplify
