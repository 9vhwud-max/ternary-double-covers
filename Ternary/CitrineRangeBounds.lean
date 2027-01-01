import Ternary.CitrineRangeRule

/-! Bounds on any witness of the three increments. -/
namespace Ternary.CitrineRange
open Cycle Lift
set_option maxHeartbeats 12530000
set_option maxRecDepth 12536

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
theorem limit (s : Rule F A g S) (p : Rise S x y d a b) :
    Limit F A g d a b (x=y) := by
  obtain ⟨u,v,w,q,h⟩ := s.found _ _ p.move
  obtain ⟨rfl,rfl,rfl⟩ := unique p q
  exact h

theorem stationary (s : Rule F A g S) (p : Rise S x y d a b) (e : d=0) :
    x=y ∧ a=0 ∧ b=0 := by
  have t := limit s p
  exact ⟨t.zero.mp e,by have h := t.gap; omega⟩

theorem changes (s : Rule F A g S) (p : Rise S x y d a b) (e : y≠x) :
    0<d ∧ b+g≤a := by
  have t := limit s p
  exact t.gap.resolve_left (fun r => e (t.zero.mp r.1).symm)

theorem bounded (s : Rule F A 1 S) (p : Rise S x y d a b) :
    d<F ∧ b<A := by
  have t := limit s p
  have h := t.gap
  have r := t.height
  exact ⟨t.signal,by omega⟩

end Ternary.CitrineRange
