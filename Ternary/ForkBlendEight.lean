import Ternary.ForkAddMultiply

/-! An adaptive eight-cell partition of the ternary cube in dimension three. -/
namespace Ternary.ForkBlend
open Cycle Lift
set_option maxHeartbeats 9340000
set_option maxRecDepth 9346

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
def side : Nat → Side
  | 1 => .one 0
  | 2 => .one 1
  | 4 => .one 2
  | 3 => .omitOne 2
  | 5 => .omitOne 1
  | _ => .omitOne 0

def block (i j k : Nat) : Box 3 := (side i,side j,side k,())

def cell (i : Fin 8) : Box 3 :=
  match i.val with
  | 0 => block 3 6 6
  | 1 => block 1 5 1
  | 2 => block 3 1 6
  | 3 => block 1 2 1
  | 4 => block 6 5 1
  | 5 => block 6 2 1
  | 6 => block 4 3 6
  | _ => block 4 4 6

def idx : List (Fin 8) := [0,1,2,3,4,5,6,7]

theorem tile : ∀ x : Point 3, tally (idx.map cell) x=1 := by
  have t : ∀ i j k : Fin 3, tally (idx.map cell) (i,j,k,())=1 := by decide
  rintro ⟨i,j,k,⟨⟩⟩
  exact t i j k

def board : Floor where
  d := 3
  Key := Fin 8
  keys := idx
  box := cell
  all := by change ∀ i : Fin 8, i∈idx; decide
  len := rfl
  tile := tile

end Ternary.ForkBlend
