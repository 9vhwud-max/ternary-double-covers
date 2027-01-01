import Ternary.NardSquareShift

/-! Arbitrary height at one fixed reliability setting. -/
namespace Ternary.NardSquare
open Cycle Lift
set_option maxHeartbeats 13630000
set_option maxRecDepth 13636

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
theorem cover (R c h : Nat) (p : 0<R) (w : c≤2^(2^R)) : line R c h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases q : h≤R
    · exact short q w
    have a := longer (ih (h-R) (by omega)) p w
    rwa [Nat.add_sub_of_le (by omega : R≤h)] at a

end Ternary.NardSquare
