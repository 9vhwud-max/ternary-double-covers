import Ternary.NardChooseShared

/-! Conditional loss and the coarse miss budget. -/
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
def quota (P : Floor) (S : P.Key → Bool) (a b : Nat) :=
  b*number P (fun x => !S x)≤a*P.keys.length

def slip (S : P.Key → Bool) (T : Issue P k) (c r : Nat) :=
  c*number P S≤c*score T+r*number P S

theorem start {c r : Nat} (v : c*P.keys.length≤c*score T+r*P.keys.length) :
    quota P (fun _ => true) 1 2 ∧ slip (fun _ => true) T c r := by
  have y : number P (fun _ => true)=P.keys.length :=
    (GroveReady.constant (k:=1) (fun _ _ => rfl)).trans (Nat.one_mul _)
  have b : number P (fun _ => false)=0 :=
    (GroveReady.constant (k:=0) (fun _ _ => rfl)).trans (Nat.zero_mul _)
  unfold quota slip
  change 2*number P (fun _ => false)≤_ ∧ _
  rw [y,b]
  exact ⟨Nat.zero_le _,v⟩

end Ternary.NardTop
