import Ternary.NardChooseRows

/-! The exact same factor for actual success. -/
namespace Ternary.NardChoose
open Cycle Lift
set_option maxHeartbeats 13530000
set_option maxRecDepth 13536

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
theorem count (a : Layer D T S g F e l) :
    score (select S T)=score T*(P.keys.length+number P (fun x => !S x)) := by
  change sumAt (fun z : P.Key × P.Key => val ((select S T).live z)) (rect P.keys P.keys)=_
  rw [BraidBranch.rectSum]
  simp only [row a]
  rw [sum,BraidBranch.scale,BraidBranch.scale,Nat.mul_add,Nat.mul_comm P.keys.length]
  rfl

end Ternary.NardChoose
