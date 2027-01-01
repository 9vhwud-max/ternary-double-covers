import Ternary.CitrinePackRead

/-! Maintain the entire queue invariant. -/
namespace Ternary.CitrinePack
open Cycle Lift
set_option maxHeartbeats 12640000
set_option maxRecDepth 12646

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
theorem add (p : Guide k F j S T) (s : Rule G A (k+1) T) :
    Guide k F (j+1) (connect k F j S T) T :=
  ⟨CitrineCenter.all p s,read p s,
   BraidSites.inherited p.small Y.rows T.f,
   BraidSites.aligned p.aligned F Y.rows T.f⟩

end Ternary.CitrinePack
