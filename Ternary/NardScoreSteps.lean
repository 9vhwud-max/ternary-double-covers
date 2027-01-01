import Ternary.NardRowGrowth

/-! One block with all lower choices hidden. -/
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
theorem run (u : ready k H c r m) {j : Nat} (t : 16^j≤e) :
    Stock (2^j*k) (j+(H+e)) e (16^j) 1 2 c (2^j*r) (16^j*m) := by
  induction j with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_add]
    exact NardRow.beginRow u e
  | succ j ih =>
    have b := ih (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) t)
    rw [Nat.pow_succ,Nat.mul_comm (16^j)] at t
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (16^j),Nat.mul_comm (2^j),
      Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,show j+1+(H+e)=1+(j+(H+e)) by omega]
    exact NardRow.more b (Nat.pow_pos (by decide)) t (by omega)

end Ternary.NardScore
