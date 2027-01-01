import Ternary.CitrineExpandPast

/-! Either preserve the old trace or enter a new interval. -/
namespace Ternary.CitrineCenter
open Cycle Lift
set_option maxHeartbeats 12610000
set_option maxRecDepth 12616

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
theorem stay (p : Guide k F j S T) (h : goes X x z)
    (m : goes (more X Y) (x,l) (z,l)) :
    ∃ d a b, Rise (connect k F j S T) (x,l) (z,l) d a b ∧
      (d=0 ↔ (x,l)=(z,l)) ∧ Track T k F (j+1) d a b := by
  obtain ⟨d,a,b,i,e,v⟩ := p.found x z h
  refine ⟨_,_,_,BraidSupply.stay i m k F j T,?_,CitrineRoom.widen v⟩
  exact ⟨fun h => Prod.ext (e.mp h) rfl,fun h => e.mpr (Prod.mk.inj h).1⟩

theorem enter (p : Guide k F j S T) (s : Rule G A (k+1) T)
    (e : Via X x z) (q : goes Y l r) (n : r≠l)
    (m : goes (more X Y) (x,l) (z,r)) :
    ∃ d a b, Rise (connect k F j S T) (x,l) (z,r) d a b ∧
      (d=0 ↔ (x,l)=(z,r)) ∧ Track T k F (j+1) d a b := by
  obtain ⟨t,b,h,i,v⟩ := CitrineAdmit.pending p s e
  obtain ⟨d,a,w,u,_⟩ := s.found _ _ q
  refine ⟨_,_,_,BraidSupply.joined v u m k F j,?_,CitrineExpand.step s u n i h j⟩
  exact ⟨fun g => False.elim (CitrineExpand.positive s u n h g),
    fun g => False.elim (n (Prod.mk.inj g).2.symm)⟩

end Ternary.CitrineCenter
