import Ternary.NardScoreSteps

/-! Final duplication within the reserved shallow interval. -/
namespace Ternary.NardScore
open Cycle Lift
set_option maxHeartbeats 13590000
set_option maxRecDepth 13596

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
theorem block (u : ready k H c r m) (t : 2^R*16^j≤e) :
    Stock (2^j*k) (j+(H+e)) e (2^R*16^j) 1 (2^(2^R)) c (2^j*r)
      (2^R*(16^j*m)) := by
  have y := Nat.le_trans (Nat.le_mul_of_pos_left (16^j) (Nat.two_pow_pos R)) t
  have v := NardChain.copies (run u y) R t (by omega)
  rwa [Nat.one_pow] at v

end Ternary.NardScore
