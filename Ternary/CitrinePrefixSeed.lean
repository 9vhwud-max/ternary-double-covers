import Ternary.CitrinePackAdd

/-! Local coordinates at the start of a level. -/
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
def seed (B : Gate k F m) : Meter (BraidPly.init B.portal) where
  f := B.portal.signal
  a := fun x => k*B.portal.signal x
  b := B.offset
  c := fun _ => 0

theorem localRise (B : Gate k F m) (q : 0<k)
    {x y : B.portal.board.Key} (e : Move (B.portal.rows x) x y) :
    ∃ d b, d<F ∧ b<k ∧ (d=0 ↔ x=y) ∧ (d=0 → b=0) ∧
       Rise (seed B) x y d (k*d) b := by
  obtain ⟨d,h,v,z⟩ := B.portal.short x y e
  have n : B.offset x≤B.offset y ∧ B.offset y<B.offset x+k := by
    by_cases t : x=y
    · subst y; omega
    have a := (B.step x y e t).2
    omega
  refine ⟨d,B.offset y-B.offset x,h,by omega,z,?_,e,v,?_,?_⟩
  · intro w
    rw [z.mp w,Nat.sub_self]
  · change k*B.portal.signal y=k*B.portal.signal x+k*d
    rw [v,Nat.mul_add]
  · exact (Nat.add_sub_of_le n.1).symm

end Ternary.CitrinePrefix
