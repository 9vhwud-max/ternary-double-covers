import Ternary.ForkKernelSplit

/-! Retiling witnesses for all five noncentral outputs. -/
namespace Ternary.ForkKernel
open Cycle Lift
set_option maxHeartbeats 9350000
set_option maxRecDepth 9356

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
variable {P Q : Floor}
open ForkOffer (Closed)
open ForkTrail (weight)

open ForkLetters (Clears Good Modular)
open ForkStocks (Stage Stock)
open ForkBlend (board cell block pitch)
def arm1 : Seat board :=
  arm [0,2,6] (block 5 3 6)
    [block 3 4 6, block 2 3 6]
    (by decide) rfl (by decide)

def arm2 : Seat board :=
  arm [0,1,2,4,6,7] (block 5 5 3)
    [block 1 5 4, block 1 2 6, block 2 5 3, block 6 5 4, block 6 2 6]
    (by decide) rfl (by decide)

def arm3 : Seat board :=
  arm [0,1,2,4] (block 3 5 5)
    [block 3 5 2, block 3 2 6, block 4 5 1]
    (by decide) rfl (by decide)

def arm4 : Seat board :=
  arm [0,2,4,5,6] (block 6 3 5)
    [block 1 3 6, block 3 4 6, block 6 3 2, block 6 4 1]
    (by decide) rfl (by decide)

def arm5 : Seat board :=
  arm [0,4,5,6,7] (block 6 6 3)
    [block 1 6 6, block 6 1 1, block 6 6 4, block 4 1 6]
    (by decide) rfl (by decide)

def arms : List (Seat board) := [arm1,arm2,arm3,arm4,arm5]

theorem outputs : boxes arms=ForkBlend.output := rfl

theorem lengths : arms.map (fun p => p.zone.length)=[3,6,4,5,5] := rfl

end Ternary.ForkKernel
