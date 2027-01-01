import Ternary.NardRangeMerge

/-! The selector sees both child flags and the head bit. -/
namespace Ternary.NardCopy
open Cycle Lift
set_option maxHeartbeats 13500000
set_option maxRecDepth 13506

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
def head (P : Floor) (c : P.Key → Nat) (S : P.Key → Bool)
    (t : (node P c).Key) : Bool :=
  !t.1 && S t.2.1 && S t.2.2

def ticks (P : Floor) (c : P.Key → Nat) (g : P.Key → Nat)
    (t : (node P c).Key) : Nat :=
  (if t.1 then 1 else 0)+g t.2.1+g t.2.2

theorem active (a : Layer D T S g F e l) {t : (node P D.c).Key}
    (h : (candidate a.law).live t=true) : head P D.c S t=true := by
  rcases t with ⟨b,x,y⟩
  obtain ⟨rfl,p,q⟩ := (MyrrhCode.readyI _ _ _ _).mp h
  simp [head,a.active _ p,a.active _ q]

end Ternary.NardCopy
