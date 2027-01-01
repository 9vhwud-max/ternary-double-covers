import Ternary.MyrrhStackVacant

/-! Distinguish a new candidate from all its predecessors. -/
namespace Ternary.MyrrhStack
open Cycle Lift
set_option maxHeartbeats 12410000
set_option maxRecDepth 12416

open ForkBoard (Floor tensor)
open ForkCells (rect)
open ForkSeat (Seat boxes)
open ForkChart (Trade)
open GrovePath (Entry Sound Move)
open GroveSeed (Slice)
open GroveSum (embed)
open DeltaRoots (add layer)
variable {P Q : Floor} {k r h R j i : Nat}
variable {x y z : P.Key}
open MyrrhSeed (Packet)
open MyrrhPlace (route push)
open MyrrhCrown (node fork steps)
variable {d F : Nat}
open MyrrhSignal (Dial Issue Range Law Clue meter)
variable {D : Dial P} {T : Issue P k} {A : Packet P k x} {B : Packet P k y}
variable {E : Dial Q} {U : Issue Q k} {w v u : Q.Key}
open MyrrhWidth (west east wRoute eRoute wRange eRange wChange eChange join)
variable {S : P.Key → Bool}
open MyrrhCake (choose casesOf westEq eastEq)
theorem cross (a : Flag D T S F R (i+1)) (b : Block E U F R i) (s : i<R)
    {p : T.live x=true} {q : U.live v=true}
    {z : (tensor P Q).Key}
    (m : z∈(west (Q:=Q) (T.give x p) w).extra)
    (n : z∈(east (P:=P) y (U.give v q)).extra)
    (t : S y=true)
    (eq : (join D E).f (x,w)=(join D E).f (y,v)) : False := by
  obtain ⟨g,rfl⟩ := wChange m
  obtain ⟨h,rfl⟩ := eChange n
  have c := a.high x p z.1 g t
  have d := b.band v q z.2 h
  change D.f x+E.f z.2=D.f z.1+E.f v at eq
  omega

end Ternary.MyrrhStack
