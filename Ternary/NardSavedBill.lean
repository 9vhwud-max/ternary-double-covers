import Ternary.NardOracleBudget

/-! Paying for both kinds of duplication. -/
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
def span (R : Nat) := 2^(5*R)

theorem amount (v : j≤R) : 2^R*16^j≤span R := by
  rw [span,show 16=2^4 from rfl,←Nat.pow_mul,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem combine (v : j≤R) (m : Nat) :
    2^R*(16^j*m)≤span R*m := by
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (amount v)

end Ternary.NardSaved
