import Ternary.ReefPulseStill

/-! A stationary arrival and a moving arrival cannot collide. -/
namespace Ternary.ReefPulse
open Cycle Lift
set_option maxHeartbeats 9810000
set_option maxRecDepth 9816

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidHold (tree)
variable {k F A N h i j t d a b u v w : Nat} {X Y : Family}
open BraidDeep (Meter goes Rise Decoder Sync)
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
open BraidCover (Cert Limits)
open BraidSplit (Band Trace)
variable {a' b' d' : Nat} {l r : Y.board.Key}
open BraidLoop (Ready)
open BraidPlan (Via)
variable {l' r' : Y.board.Key}
open BraidSupply (connect)
open ReefSlots (Same)
theorem mixed (p : Ready k F N j S T) (s : Cert k F N h T)
    (m : goes (more X Y) (x,r) (z,r)) (n : goes (more X Y) (y,l) (z,r))
    (e : Same N (connect k F j S T) (x,r) (y,l))
    (a : goes X x z) (b : Via X y z) (c : goes Y l r) (q : r≠l) : False := by
  obtain ⟨d,a₀,b₀,v,_,t⟩ := p.trace _ _ a
  obtain ⟨u,o,w⟩ := BraidPlan.pending p s b
  obtain ⟨d',a',b',i,_⟩ := s.counted _ _ c
  have g := BraidSupply.stay v m k F j T
  have g' := BraidSupply.enter w i n k F j
  obtain ⟨l₁,l₂⟩ := ReefSlots.equal g g' e
  have h₁ := BraidCount.strict s t i o l₁ q
  omega

end Ternary.ReefPulse
