import Ternary.CitrineCenterAll

/-! No fixed-child move mimics a new interval. -/
namespace Ternary.CitrineFill
open Cycle Lift
set_option maxHeartbeats 12620000
set_option maxRecDepth 12626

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
theorem mixed (p : Guide k F j S T) (s : Rule G A (k+1) T)
    (h : goes X x z) (e : Via X y z) (q : goes Y l r) (n : r≠l)
    (m : goes (more X Y) (x,r) (z,r)) (u : goes (more X Y) (y,l) (z,r))
    (f : (connect k F j S T).f (x,r)=(connect k F j S T).f (y,l))
    (a : (connect k F j S T).b (x,r)=(connect k F j S T).b (y,l)) : False := by
  obtain ⟨d,c,b,i,_,v⟩ := p.found x z h
  obtain ⟨t,b',mt,kb,w⟩ := CitrineAdmit.pending p s e
  obtain ⟨d',c',z',g,_⟩ := s.found _ _ q
  have l := BraidSupply.stay i m k F j T
  have l' := BraidSupply.joined w g u k F j
  obtain ⟨e₁,e₂⟩ := BraidDeep.common l l' f a
  have lo := (CitrineExpand.region s g n kb j).1
  have hi := CitrineExpand.previous s v g n mt e₁
  omega

end Ternary.CitrineFill
