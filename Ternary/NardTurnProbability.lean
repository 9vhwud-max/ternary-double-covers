import Ternary.NardTopPreserve

/-! Bounding the failure of two simultaneous trials. -/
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
theorem fraction (q : quota P S a b) :
    quota (tensor P P) (either P S) (a*a) (b*b) := by
  have x := complement (P:=tensor P P) (either P S)
  rw [GroveForest.cells] at x
  have t := NardBand.clear (P:=P) (S:=S)
  have w : number (tensor P P) (fun z => !(either P S z))=
      number P (fun z => !S z)*number P (fun z => !S z) := by omega
  unfold quota
  rw [GroveForest.cells,w,Nat.mul_mul_mul_comm b b,Nat.mul_mul_mul_comm a a]
  exact Nat.mul_le_mul q q

theorem density (q : quota P S 1 2) : P.keys.length≤2*number P S := by
  have e := complement (P:=P) S
  unfold quota at q
  omega

end Ternary.NardTurn
