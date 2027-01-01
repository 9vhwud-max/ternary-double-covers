import Ternary.CitrineCenterTwo

/-! The augmented trace for every move. -/
namespace Ternary.CitrineCenter
open Cycle Lift
set_option maxHeartbeats 12610000
set_option maxRecDepth 12616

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
theorem all (p : Guide k F j S T) (s : Rule G A (k+1) T) :
    ∀ a b, goes (more X Y) a b → ∃ d u v,
      Rise (connect k F j S T) a b d u v ∧ (d=0 ↔ a=b) ∧
      Track T k F (j+1) d u v := by
  rintro ⟨x,l⟩ ⟨z,r⟩ m
  rcases BraidSupply.classify m with ⟨e,rfl⟩|⟨e,q,n⟩
  · exact stay p e m
  exact enter p s e q n m

end Ternary.CitrineCenter
