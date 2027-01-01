import Ternary.NardTurnEight

/-! Joint parameters for the two readings of eligibility. -/
namespace Ternary.NardBias
open Cycle Lift
set_option maxHeartbeats 13560000
set_option maxRecDepth 13566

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
def Stock (k F e l a b c r m : Nat) :=
  ∃ P : Floor, ∃ D : Dial P, ∃ T : Issue P k, ∃ S g,
    Layer D T S g F e l ∧ quota P S a b ∧ slip S T c r ∧ P.d+1≤m

theorem twice (u : Stock k F e l a b c r m) (q : l+l≤e) (w : e≤F) :
    Stock k F e (l+l) (a*a) (b*b) c r (2*m) := by
  obtain ⟨P,D,T,S,g,v,i,t,p⟩ := u
  exact ⟨_,_,_,_,_,NardRange.merge v q w,NardTurn.fraction i,NardTop.hold v t,
    by change P.d+P.d+1≤_; omega⟩

end Ternary.NardBias
