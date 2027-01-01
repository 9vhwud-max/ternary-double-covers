import Ternary.NardCacheMajority

/-! A binary exponential arity with polynomial dimension in the arity. -/
namespace Ternary.NardCache
open Cycle Lift
set_option maxHeartbeats 13640000
set_option maxRecDepth 13646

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
open NardRow (ready)
open NardSaved (span)
open NardAccount (line)
def width (s h : Nat) := h*(s+1+span (s+1))+1

theorem gate (h s : Nat) (u : h≤2^s) (m : Nat) (p : 2*m≤2^h) :
    ∃ B : MyrrhBloom.Gate (2^h) (width s h) m, B.portal.board.d+1≤span (h+(s+1)) := by
  obtain ⟨P,D,T,t,a,b⟩ := live h (s+1) (Nat.succ_pos _) (budget s h u)
  exact ⟨MyrrhBloom.gate t (Nat.le_of_lt b) p,a⟩

end Ternary.NardCache
