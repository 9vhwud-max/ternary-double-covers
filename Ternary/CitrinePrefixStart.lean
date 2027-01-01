import Ternary.CitrinePrefixSeed

/-! An initial reading independent of the number of keys. -/
namespace Ternary.CitrinePrefix
open Cycle Lift
set_option maxHeartbeats 12650000
set_option maxRecDepth 12656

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
theorem start (B : Gate k F m) (q : 0<k) (T : Meter Y) :
    Guide k F 0 (seed B) T where
  found := by
    intro x y e
    obtain ⟨d,b,h,v,z,n,m⟩ := localRise B q e
    exact ⟨_,_,_,m,z,CitrineRoom.base T h v n⟩
  read := B.full
  small := GroveBulk.fit B.portal
  aligned := B.portal.align

end Ternary.CitrinePrefix
