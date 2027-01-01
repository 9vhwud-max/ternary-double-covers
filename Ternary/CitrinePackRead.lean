import Ternary.CitrineSplitMoving

/-! Both channels together determine the source. -/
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
theorem read (p : Guide k F j S T) (s : Rule G A (k+1) T) :
    Read (connect k F j S T) := by
  rintro ⟨x,l⟩ ⟨y,l'⟩ ⟨z,r⟩ m n e a
  rcases BraidSupply.classify m with ⟨u,rfl⟩|⟨u,v,t⟩ <;>
    rcases BraidSupply.classify n with ⟨q,rfl⟩|⟨q,g,h⟩
  · exact Prod.ext (CitrineFill.fixed p u q e a) rfl
  · exact False.elim (CitrineFill.mixed p s u q g h m n e a)
  · exact False.elim (CitrineFill.mixed p s q u v t n m e.symm a.symm)
  · exact CitrineSplit.moving p s u q v g m n e a

end Ternary.CitrinePack
