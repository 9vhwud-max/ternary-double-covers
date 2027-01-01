import Ternary.CitrineJointFold

/-! Dimension and mean at one arbitrary-arity level. -/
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
theorem width (B : Gate k F m) (Y : Family) :
    (expand (BraidPly.init B.portal) Y k).board.d=B.portal.board.d+k*Y.board.d :=
  BraidPly.dimension _ _ _

theorem mean (B : Gate k F m) (v : BraidKeys.Mean n Y.rows) :
    BraidKeys.Mean (n*m) (expand (BraidPly.init B.portal) Y k).rows := by
  have g := BraidPly.credit (BraidPly.init B.portal) Y (BraidLocal.start B.portal n) v k
  have b := BraidPly.bound (BraidPly.init B.portal) Y B.portal.bound k
  rw [Nat.sub_self] at b
  exact BraidLocal.finish g b

end Ternary.CitrineJoint
