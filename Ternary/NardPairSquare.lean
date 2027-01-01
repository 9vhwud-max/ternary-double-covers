import Ternary.NardPairBounds

/-! Counting the two coarse child events. -/
namespace Ternary.NardPair
open Cycle Lift
set_option maxHeartbeats 13510000
set_option maxRecDepth 13516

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
theorem product (S : P.Key → Bool) :
    sumAt (fun x : P.Key × P.Key => val (S x.1 && S x.2))
      (rect P.keys P.keys)=number P S*number P S := by
  have f : ∀ a b, val (a && b)=val a*val b := by decide
  rw [BraidBranch.rectSum]
  simp only [f,BraidBranch.scale]
  unfold number
  have h (w : P.Key) :
      val (S w)*sumAt (fun t => val (S t)) P.keys=
      sumAt (fun t => val (S t)) P.keys*val (S w) := Nat.mul_comm _ _
  simp only [h,BraidBranch.scale]

theorem first (S : P.Key → Bool) (c : P.Key → Nat) :
    number (node P c) (head P c S)=number P S*number P S := by
  let M := rect P.keys P.keys
  change sumAt (fun z : Bool × P.Key × P.Key => val (head P c S z))
    (DeltaShift.both M)=_
  rw [MyrrhShelf.rows]
  have z : sumAt (fun _ : P.Key × P.Key => val false) M=0 :=
    (GroveReady.constant (k:=0) (fun _ _ => rfl)).trans (Nat.zero_mul _)
  simp only [head,Bool.not_false,Bool.true_and,Bool.not_true,Bool.false_and,z,Nat.add_zero]
  exact product S

end Ternary.NardPair
