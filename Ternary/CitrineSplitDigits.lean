import Ternary.CitrineFillFixed

/-! Separate root and child signals by a mixed-radix digit. -/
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
theorem localEqual (p : Guide k F j S T) (s : Rule G A (k+1) T)
    (h : Via X x z) (e : Via X y z) (q : goes Y l r) (n : goes Y l' r)
    (m : goes (more X Y) (x,l) (z,r)) (u : goes (more X Y) (y,l') (z,r))
    (f : (connect k F j S T).f (x,l)=(connect k F j S T).f (y,l')) :
    x=y ∧ T.f l=T.f l' ∧ T.a l=T.a l' := by
  obtain ⟨t,b,g,_,w⟩ := CitrineAdmit.pending p s h
  obtain ⟨t',b',g',_,w'⟩ := CitrineAdmit.pending p s e
  obtain ⟨d,a,v,c,_⟩ := s.found _ _ q
  obtain ⟨d',a',v',c',_⟩ := s.found _ _ n
  have i := (BraidSupply.joined w c m k F j).first
  have i' := (BraidSupply.joined w' c' u k F j).first
  rw [f] at i
  obtain ⟨b₁,b₂⟩ := BraidSplit.split g g' (Nat.add_left_cancel (i.symm.trans i'))
  have eq : S.f x=S.f y := by have v := w.first; have r := w'.first; omega
  have eq' : T.f l=T.f l' := by have v := c.first; have r := c'.first; omega
  exact ⟨CitrineGuide.via p h e eq,eq',BraidDeep.fixed s.sync c c' eq'⟩

end Ternary.CitrineSplit
