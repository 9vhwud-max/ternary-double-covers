import Ternary.NardPairSquare

/-! Failure probabilities square under two-copy choice. -/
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
theorem both (a : Law D T F) :
    score (candidate a)=score T*score T :=
  NardPair.first T.live D.c

theorem clear :
    number (tensor P P) (either P S)+
      number P (fun x => !S x)*number P (fun x => !S x)=P.keys.length*P.keys.length := by
  have h := complement (P:=tensor P P) (either P S)
  rw [GroveForest.cells] at h
  rw [←h]
  congr 1
  have r : (fun x => !(either P S x))=
      (fun x : P.Key × P.Key => !S x.1 && !S x.2) := by
    funext x
    simp [either]
  rw [r]
  exact (NardPair.product _).symm

end Ternary.NardBand
