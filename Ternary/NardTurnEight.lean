import Ternary.NardTurnProbability

/-! Eight tries restore the half-density invariant. -/
namespace Ternary.NardTurn
open Cycle Lift
set_option maxHeartbeats 13550000
set_option maxRecDepth 13556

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
theorem headQuota (q : quota P S 1 2) (D : Dial P) :
    quota (node P D.c) (head P D.c S) 7 8 := by
  have x := complement (P:=node P D.c) (head P D.c S)
  rw [MyrrhTraceback.nodeSize,NardPair.first] at x
  have h := Nat.mul_le_mul (density q) (density q)
  rw [Nat.mul_mul_mul_comm 2 _ 2] at h
  unfold quota
  rw [MyrrhTraceback.nodeSize]
  omega

theorem eight (q : quota P S (7^8) (8^8)) : quota P S 1 2 := by
  unfold quota at *
  have a : 7^8=5764801 := by decide
  have b : 8^8=16777216 := by decide
  rw [a,b] at q
  omega

end Ternary.NardTurn
