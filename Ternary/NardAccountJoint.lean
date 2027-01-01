import Ternary.NardAccountInitial

/-! Joining complete blocks on independent copies. -/
namespace Ternary.NardAccount
open Cycle Lift
set_option maxHeartbeats 13620000
set_option maxRecDepth 13626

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
theorem addRow (y : ready (2^h) (h*(R+span R)) c (2^h-1) m)
    (p : 0<j) (q : j≤R) (w : c≤2^(2^R)) :
    ready (2^(j+h)) ((j+h)*(R+span R)) c (2^(j+h)-1) (span R*m) := by
  have a := NardOracle.assemble y (NardSaved.amount q) w
  rw [←Nat.pow_add] at a
  exact NardOracle.tighten a (NardSaved.ticks h j R p (by omega))
    (NardSaved.loss h j p) (NardSaved.combine q m)

end Ternary.NardAccount
