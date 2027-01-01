import Ternary.NardBandMiss

/-! An exact polynomial factor for coarse eligibility. -/
namespace Ternary.NardBand
open Cycle Lift
set_option maxHeartbeats 13520000
set_option maxRecDepth 13526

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
theorem factorization :
    number (tensor P P) (either P S)=
      number P S*(P.keys.length+number P (fun x => !S x)) := by
  have c := complement (P:=P) S
  have f := clear (P:=P) (S:=S)
  apply Nat.add_right_cancel (m:=number P (fun x => !S x)*number P (fun x => !S x))
  rw [f,←c]
  simp only [Nat.mul_add,Nat.add_mul]
  rw [Nat.mul_comm (number P (fun x => !S x)) (number P S)]
  omega

end Ternary.NardBand
