import Ternary.ForkOfferClosed

/-! Counting the cells visited by all live seats, with multiplicity. -/
namespace Ternary.ForkTrail
open Cycle Lift
set_option maxHeartbeats 9260000
set_option maxRecDepth 9266

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
variable {P Q : Floor}
open ForkOffer (Closed)
def weight (U : List (Seat P)) : Nat := (U.map (fun p => p.zone.length)).sum

theorem zero : weight ([] : List (Seat P))=0 := rfl

theorem step (p : Seat P) (U : List (Seat P)) :
    weight (p::U)=p.zone.length+weight U := by
  simp [weight]

theorem plus (U V : List (Seat P)) : weight (U++V)=weight U+weight V := by
  simp [weight]

theorem one (p : Seat P) : weight [p]=p.zone.length := by rw [step,zero,Nat.add_zero]

theorem positive (p : Seat P) : 0<p.zone.length := by
  obtain ⟨R,h,_⟩ := p.cut
  rw [List.length_map] at h
  omega

theorem mul (p : Seat P) (q : Seat Q) :
    (cross p q).zone.length=p.zone.length*q.zone.length := ForkCells.length _ _

end Ternary.ForkTrail
