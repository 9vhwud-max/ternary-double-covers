import Ternary.DeltaShiftAnchor

/-! Two independent tilings of the two pieces of a new coordinate. -/
namespace Ternary.DeltaUnits
open Cycle Lift
set_option maxHeartbeats 10020000
set_option maxRecDepth 10026

open ForkBoard (Floor)
open ForkCut (Extract)
open ForkSeat (Seat boxes)
open ForkOffer (Closed)
open ForkLetters (Clears Good)
open ForkProof (Room)
variable {α : Type} {n h k r s : Nat} {P : Floor}
open DeltaRoots (add layer main extra child flip)
open DeltaShift (Fits Pivot row both decideAt)
variable {a : P.Key} {g : P.Key → Box P.d}
def stair (P : Floor) (g : P.Key → Box P.d) (h : Fits P g) : Floor where
  d := P.d+1
  Key := Bool × P.Key
  keys := both P.keys
  box := decideAt main P.box g
  all := fun z => DeltaShift.inside z.1 (P.all z.2)
  len := by rw [DeltaShift.length,P.len,Nat.pow_succ,Nat.mul_comm]
  tile := DeltaShift.tile (P:=P) main P.tile h

def old (u : Fits P g) (x : P.Key) : (stair P g u).Key := (false,x)
def fresh (u : Fits P g) (x : P.Key) : (stair P g u).Key := (true,x)

theorem keep (u : Fits P g) (x : P.Key) :
    (stair P g u).box (old u x)=add main (P.box x) := rfl

theorem openCell (u : Fits P g) (x : P.Key) :
    (stair P g u).box (fresh u x)=add extra (g x) := rfl

end Ternary.DeltaUnits
