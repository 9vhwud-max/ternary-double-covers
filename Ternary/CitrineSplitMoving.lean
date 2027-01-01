import Ternary.CitrineSplitDigits

/-! Recover both sources when both children move. -/
namespace Ternary.CitrineSplit
open Cycle Lift
set_option maxHeartbeats 12630000
set_option maxRecDepth 12636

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
theorem moving (p : Guide k F j S T) (s : Rule G A (k+1) T)
    (h : Via X x z) (e : Via X y z) (q : goes Y l r) (n : goes Y l' r)
    (m : goes (more X Y) (x,l) (z,r)) (u : goes (more X Y) (y,l') (z,r))
    (f : (connect k F j S T).f (x,l)=(connect k F j S T).f (y,l'))
    (a : (connect k F j S T).b (x,l)=(connect k F j S T).b (y,l')) :
    (x,l)=(y,l') := by
  obtain ⟨rfl,b,c⟩ := localEqual p s h e q n m u f
  change S.b x+j*T.a l+T.b l=S.b x+j*T.a l'+T.b l' at a
  rw [c] at a
  exact Prod.ext rfl (s.read _ _ _ q n b (Nat.add_left_cancel a))

end Ternary.CitrineSplit
