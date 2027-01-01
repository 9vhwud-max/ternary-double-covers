import Ternary.CitrineFillSeparate

/-! Cancellation on two unchanged child factors. -/
namespace Ternary.CitrineFill
open Cycle Lift
set_option maxHeartbeats 12620000
set_option maxRecDepth 12626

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
open CitrineTall (pad)
open CitrineRoom (Window Track)
open CitrineGuide (Guide)
theorem fixed (p : Guide k F j S T) (h : goes X x z) (q : goes X y z)
    (f : (connect k F j S T).f (x,r)=(connect k F j S T).f (y,r))
    (a : (connect k F j S T).b (x,r)=(connect k F j S T).b (y,r)) : x=y := by
  apply p.read x y z h q
  · exact Nat.add_right_cancel f
  exact Nat.add_right_cancel (Nat.add_right_cancel a)

end Ternary.CitrineFill
