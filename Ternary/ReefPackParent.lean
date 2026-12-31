import Ternary.ReefPulseMixed

/-! Recovering the parent origin from two moving arrivals. -/
namespace Ternary.ReefPack
open Cycle Lift
set_option maxHeartbeats 9820000
set_option maxRecDepth 9826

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
theorem parent (p : Ready k F N j S T) (s : Cert k F N h T)
    (m : goes (more X Y) (x,l) (z,r)) (n : goes (more X Y) (y,l') (z,r))
    (e : Same N (connect k F j S T) (x,l) (y,l'))
    (a : Via X x z) (b : Via X y z) (c : goes Y l r) (g : goes Y l' r) :
    x=y := by
  obtain ⟨t,u,w⟩ := BraidPlan.pending p s a
  obtain ⟨t',u',w'⟩ := BraidPlan.pending p s b
  obtain ⟨d,a₀,b₀,i,_⟩ := s.counted _ _ c
  obtain ⟨d',a',b',i',_⟩ := s.counted _ _ g
  have h := BraidSupply.enter w i m k F j
  have h' := BraidSupply.enter w' i' n k F j
  have q := (BraidSplit.split u u' (ReefSlots.equal h h' e).1).1
  apply BraidPlan.recover p a b
  have q₁ := w.first
  have q₂ := w'.first
  omega

end Ternary.ReefPack
