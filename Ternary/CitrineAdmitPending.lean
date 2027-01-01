import Ternary.CitrineAdmitLocal

/-! Reading both counters on the next slot. -/
namespace Ternary.CitrineAdmit
open Cycle Lift
set_option maxHeartbeats 12590000
set_option maxRecDepth 12596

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
theorem pivot (p : Guide k F j S T) (s : Rule G A (k+1) T)
    (e : Via X x z) : ∃ t b, t<F ∧ b<k ∧
        S.f z=S.f x+t ∧ S.a z=S.a x+k*t ∧ S.b z=S.b x+b := by
  obtain ⟨t,b,v,h,q⟩ := pending p s e
  exact ⟨t,b,v,h,q.first,q.height,q.index⟩

theorem viaMove (e : Via X x z) : goes X x z := by
  obtain ⟨q,h,m⟩ := e
  exact (X.sound x).inside _ (List.mem_of_getElem? h) _ m

end Ternary.CitrineAdmit
