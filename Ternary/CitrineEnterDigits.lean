import Ternary.CitrineJointMean

/-! Two residues suffice to recover both readings. -/
namespace Ternary.CitrineEnter
open Cycle Lift
set_option maxHeartbeats 12670000
set_option maxRecDepth 12676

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
open ReefPair (Coloring)
open BraidKeys (Mean)
open ReefNumber (Yield)
variable {J H L M R D N h s : Nat}
def tint (F A : Nat) (S : Meter X) (x : X.board.Key) :=
  S.f x%F+F*(S.b x%A)

theorem recover (s : Rule F A 1 S) (p : 0<F) (m : goes X x z) (n : goes X y z)
    (e : tint F A S x=tint F A S y) : x=y := by
  obtain ⟨f,b⟩ := BraidSplit.split (Nat.mod_lt _ p) (Nat.mod_lt _ p) e
  obtain ⟨d,a,b₁,g,_⟩ := s.found _ _ m
  obtain ⟨u,v,b₂,h,_⟩ := s.found _ _ n
  obtain ⟨l,t⟩ := CitrineRange.bounded s g
  obtain ⟨l',t'⟩ := CitrineRange.bounded s h
  exact s.read _ _ _ m n (ReefMove.lift l l' (g.first.symm.trans h.first) f)
    (ReefMove.lift t t' (g.index.symm.trans h.index) b)

end Ternary.CitrineEnter
