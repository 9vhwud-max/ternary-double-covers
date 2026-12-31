import Ternary.ForkProofRoom

/-! The explicit numerical separation behind the power improvement. -/
namespace Ternary.ForkSolution
open Cycle Lift
set_option maxHeartbeats 9390000
set_option maxRecDepth 9396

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
open ForkProof (Room)
set_option exponentiation.threshold 1024
def arity := 5^512/2
def radius := 2*23^512/5^512+1
def alphabet := 4*radius+1
def rate := arity/2
def width := 8*arity*alphabet

theorem size : 2*arity≤5^512 := by decide

theorem cost : 2*23^512≤(radius+1)*5^512 := by decide

theorem positive : 0<radius := by decide

theorem twice : arity=2*rate := by decide

theorem ample : 2≤rate := by decide

theorem gap : width^51≤rate^100 := by decide

end Ternary.ForkSolution
