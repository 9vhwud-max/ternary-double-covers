import Ternary.CitrineTallSync

/-! Adding space for a parent address. -/
namespace Ternary.CitrineBoost
open Cycle Lift
set_option maxHeartbeats 12550000
set_option maxRecDepth 12556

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
theorem padded (s : Rule F A 1 S) (k : Nat) : Rule F (A+k*F) (k+1) (pad k S) where
  found := by
    intro x y m
    obtain ⟨d,a,b,p,g⟩ := s.found _ _ m
    exact ⟨_,_,_,CitrineTall.raise p k,CitrineTall.enlarge g k⟩
  sync := CitrineTall.sync s k
  read := s.read

theorem slack (s : Rule F A (k+1) S) (p : Rise S x y d a b) (e : 0<d) :
    b+k<a := by
  have h := (limit s p).gap
  omega

end Ternary.CitrineBoost
