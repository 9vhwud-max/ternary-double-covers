import Ternary.NardChainCopies

/-! Eightfold fallback to retain a fixed majority threshold. -/
namespace Ternary.NardChain
open Cycle Lift
set_option maxHeartbeats 13570000
set_option maxRecDepth 13576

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
open MyrrhCode (candidate)
open MyrrhChain (put)
open GroveReady (sumAt)
variable {α β : Type}
open MyrrhShelf (val score)
variable {g : P.Key → Nat} {e l L M a b c m n s H : Nat}
open NardCoarse (Layer)
open NardShift (delay)
open NardGuess (either select two)
open NardCopy (head ticks)
open NardPair (number complement)
open NardTop (quota slip)
open NardBias (Stock)
theorem multiple (u : Stock k F e l 7 8 c r m) (p : 8*l≤e) (w : e≤F) :
    Stock k F e (8*l) 1 2 c r (8*m) := by
  obtain ⟨P,D,T,S,g,v,q,t,h⟩ := copies u 3 p w
  exact ⟨P,D,T,S,g,v,NardTurn.eight q,t,h⟩

end Ternary.NardChain
