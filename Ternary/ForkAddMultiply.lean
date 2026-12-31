import Ternary.ForkAddClose

/-! Iteration of any modular starting packet. -/
namespace Ternary.ForkAdd
open Cycle Lift
set_option maxHeartbeats 9330000
set_option maxRecDepth 9336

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
open ForkLetters (Clears Good Modular digit)
variable {f : P.Key → Nat} {g : Q.Key → Nat} {b : Q.Key}
open ForkRoutes (liftAt expand)
variable {a : P.Key} {U W : List (Seat P)} {V : List (Seat Q)} {p : Seat P}
open ForkStocks (Stage Stock)
theorem base : Stock 1 1 := by
  have e : Clears (fun _ : ForkBoard.unit.Key => 0) () := by
    intro x; cases x; exact ⟨fun _ => rfl, fun _ => rfl⟩
  exact ForkStocks.finish (ForkStocks.idle ForkBoard.unit () _ e rfl)

theorem powers (u : Stage a f U []) (h : Nat) :
    Stock (U.length^h) (weight U^h) := by
  induction h with
  | zero => exact base
  | succ h ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm _ U.length,Nat.mul_comm _ (weight U)]
    exact compose u ih

end Ternary.ForkAdd
