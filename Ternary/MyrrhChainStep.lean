import Ternary.MyrrhChainBit

/-! Appending a new priority test. -/
namespace Ternary.MyrrhChain
open Cycle Lift
set_option maxHeartbeats 12430000
set_option maxRecDepth 12436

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
open MyrrhStack (Flag Block cross)
open MyrrhCode (candidate)
noncomputable def put (a : Law D T F) (U : Issue Q (2*k)) :
    Issue (tensor (node P D.c) Q) (2*k) :=
  choose (readBit P D) (candidate a) U

theorem step {U : Issue Q (2*k)} (a : Law D T F) (b : Block E U (R+F) R i) (s : i<R) :
    Block (join (meter D k R (i+1)) E) (put a U) (R+F) R (i+1) :=
  MyrrhCrowned.prepend (head a s) b s

theorem off (a : Law D T F) (U : Issue Q (2*k)) (x y : P.Key) (w : Q.Key) :
    (put a U).live ((false,x,y),w)=(T.live x && T.live y) := by
  simp [put,choose,readBit,candidate,MyrrhCode.ready]

theorem on (a : Law D T F) (U : Issue Q (2*k)) (x y : P.Key) (w : Q.Key) :
    (put a U).live ((true,x,y),w)=U.live w := rfl

end Ternary.MyrrhChain
