import Ternary.CitrineTraceGap

/-! A moving stack of open slots. -/
namespace Ternary.CitrineGuide
open Cycle Lift
set_option maxHeartbeats 12580000
set_option maxRecDepth 12586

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
structure Guide (k F j : Nat) (S : Meter X) (T : Meter Y) : Prop where
  found : ∀ x y, goes X x y → ∃ d a b, Rise S x y d a b ∧
    (d=0 ↔ x=y) ∧ Track T k F j d a b
  read : Read S
  small : Small F S.f X.rows
  aligned : Aligned S.f X.rows

theorem trace (p : Guide k F j S T) (g : Rise S x y d a b) : Track T k F j d a b := by
  obtain ⟨u,v,w,q,_,h⟩ := p.found x y g.move
  obtain ⟨rfl,rfl,rfl⟩ := CitrineRange.unique g q
  exact h

end Ternary.CitrineGuide
