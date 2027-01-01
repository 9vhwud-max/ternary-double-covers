import Ternary.NardSavedBill

/-! A failed block is charged once rather than once per node. -/
namespace Ternary.NardSaved
open Cycle Lift
set_option maxHeartbeats 13610000
set_option maxRecDepth 13616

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
theorem loss (h j : Nat) (p : 0<j) :
    2^j*(2^h-1)+1≤2^(j+h)-1 := by
  have y : 2^j*(2^h-1)+2^j=2^j*2^h := by
    rw [←Nat.mul_succ]; exact congrArg (2^j*·) (Nat.sub_add_cancel (Nat.two_pow_pos h))
  have q : 2≤2^j := Nat.pow_le_pow_right (n:=2) (by decide) p
  rw [Nat.pow_add]
  omega

theorem ticks (h j R : Nat) (p : 0<j) (t : 0<R) :
    j+(h*(R+span R)+span R)≤(j+h)*(R+span R) := by
  rw [Nat.add_mul j h,Nat.mul_add j R]
  have a := Nat.le_mul_of_pos_left (span R) p
  have i := Nat.le_mul_of_pos_right j t
  omega

end Ternary.NardSaved
