import Ternary.CitrinePrefixStart

/-! Lifting over the full slot list with a padded child. -/
namespace Ternary.CitrineJoint
open Cycle Lift
set_option maxHeartbeats 12660000
set_option maxRecDepth 12666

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
theorem partialLevel (B : Gate k F m) (q : 0<k) (s : Rule G A (k+1) T)
    (j : Nat) : ∃ S : Meter (expand (BraidPly.init B.portal) Y j), Guide k F j S T := by
  induction j with
  | zero => exact ⟨_,CitrinePrefix.start B q T⟩
  | succ j ih =>
    obtain ⟨S,h⟩ := ih
    exact ⟨_,CitrinePack.add h s⟩

theorem level (B : Gate k F m) (q : 0<k) (s : Rule G A 1 T) :
    ∃ S : Meter (expand (BraidPly.init B.portal) Y k),
      Rule (F*G) (k*F+k*(A+k*G)) 1 S := by
  have s' := CitrineBoost.padded s k
  obtain ⟨S,p⟩ := partialLevel B q s' k
  exact ⟨S,CitrineGuide.done p s' q⟩

end Ternary.CitrineJoint
