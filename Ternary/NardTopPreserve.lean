import Ternary.NardTopQuota

/-! Exact conditional preservation and the cost of a binary head. -/
namespace Ternary.NardTop
open Cycle Lift
set_option maxHeartbeats 13540000
set_option maxRecDepth 13546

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
theorem scale {u v X : Nat} (s : c*u≤c*v+r*u) :
    c*(u*X)≤c*(v*X)+r*(u*X) := by
  have h := Nat.mul_le_mul_right X s
  rwa [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at h

theorem hold (v : Layer D T S g F e l) (s : slip S T c r) :
    slip (either P S) (select S T) c r := by
  unfold slip
  rw [NardChoose.count v,NardBand.factorization]
  exact scale s

theorem branch (v : Layer D T S g F e l) (s : slip S T c r) :
    slip (head P D.c S) (candidate v.law) c (2*r) := by
  unfold slip
  rw [NardPair.first,NardBand.both]
  exact MyrrhRead.square (NardPair.bounds v).1 s

end Ternary.NardTop
