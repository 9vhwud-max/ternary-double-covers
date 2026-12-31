import Ternary.ForkPartsResidues

/-! Stationary forks with weight growth strictly below the square. -/
namespace Ternary.ForkParts
open Cycle Lift
set_option maxHeartbeats 9360000
set_option maxRecDepth 9366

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
open ForkKernel (arms arm1 arm2 arm3 arm4 arm5)
theorem mass : weight arms=23 := rfl

theorem count : arms.length=5 := rfl

theorem stationary (h : Nat) : Stock (5^h) (23^h) := by
  have y := ForkAdd.powers seed h
  rw [mass,count] at y
  exact y

theorem strict {h : Nat} (p : 0<h) : 23^h < (5^h)^2 := by
  rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt p)

end Ternary.ForkParts
