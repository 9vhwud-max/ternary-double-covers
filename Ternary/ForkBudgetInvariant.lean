import Ternary.ForkBudgetGraft

/-! Two conserved budgets for one graft. -/
namespace Ternary.ForkBudget
open Cycle Lift
set_option maxHeartbeats 9310000
set_option maxRecDepth 9316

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
theorem heads (U W : List (Seat P)) (p : Seat P) (V : List (Seat Q)) (b : Q.Key) :
    (expand W p V b).length+(liftAt (Q:=Q) U b).length*V.length=
      W.length+(p::U).length*V.length := by
  rw [ForkRoutes.size,ForkRoutes.count,List.length_cons,Nat.succ_mul]
  omega

theorem areas (U W : List (Seat P)) (p : Seat P) (V : List (Seat Q)) (b : Q.Key) :
    weight (expand W p V b)+weight (liftAt (Q:=Q) U b)*weight V=
      weight W+weight (p::U)*weight V := by
  rw [ForkRoutes.volume,ForkRoutes.stable,ForkTrail.step,Nat.add_mul,Nat.add_assoc]

theorem less (U : List (Seat P)) (p : Seat P) (b : Q.Key) :
    (liftAt (Q:=Q) U b).length < (p::U).length := by
  rw [ForkRoutes.count,List.length_cons]; omega

end Ternary.ForkBudget
