import Ternary.CitrineTallPad

/-! A padded rise keeps synchronization. -/
namespace Ternary.CitrineTall
open Cycle Lift
set_option maxHeartbeats 12540000
set_option maxRecDepth 12546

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
theorem strip (s : Rule F A 1 S) (p : Rise (pad k S) x y d a b) :
    ∃ t, Rise S x y d t b ∧ a=t+k*d := by
  obtain ⟨u,v,w,q,_⟩ := s.found x y p.move
  obtain ⟨rfl,rfl,rfl⟩ := CitrineRange.unique p (raise q k)
  exact ⟨v,q,rfl⟩

theorem sync (s : Rule F A 1 S) (k : Nat) : Sync (pad k S) := by
  intro x y z w d a b u v p q
  obtain ⟨r,m,e⟩ := strip s p
  obtain ⟨t,n,h⟩ := strip s q
  rw [e,h,s.sync _ _ _ _ _ _ _ _ _ m n]

end Ternary.CitrineTall
