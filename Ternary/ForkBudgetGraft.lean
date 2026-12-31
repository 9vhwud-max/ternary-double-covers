import Ternary.ForkMovesReplace

/-! A closed continuation in terms of unprocessed and completed lists. -/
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
theorem concat (U W : List (Seat P)) (b : Q.Key) :
    liftAt (Q:=Q) (U++W) b=liftAt (Q:=Q) U b++liftAt (Q:=Q) W b := by
  simp [liftAt,pair,rect,List.flatMap_append]

theorem graft (s : Closed (P.box a) (boxes ((p::U)++W)))
    (h : Closed (Q.box b) (boxes V)) :
    Closed ((tensor P Q).box (a,b)) (boxes (liftAt (Q:=Q) U b++expand W p V b)) := by
  have e : boxes (liftAt (Q:=Q) U b++expand W p V b)=
      prod (boxes (U++W)) [Q.box b]++prod [p.live] (boxes V) := by
    rw [expand,←List.append_assoc,←concat,ForkSeat.lists,liftAt,
      ForkSeat.amount,ForkSeat.amount]
    rfl
  rw [e]
  rw [List.cons_append,ForkSeat.one] at s
  exact ForkMoves.replace s h

end Ternary.ForkBudget
