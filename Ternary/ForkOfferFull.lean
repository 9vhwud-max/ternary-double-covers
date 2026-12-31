import Ternary.ForkChartExtend

/-! Completing one seat to a partition of the entire cube. -/
namespace Ternary.ForkOffer
open Cycle Lift
set_option maxHeartbeats 9250000
set_option maxRecDepth 9256

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
variable {P Q : Floor}
theorem fill (p : Seat P) : ∃ U : List (Box P.d), 1+U.length=2^P.d ∧
    ∀ x, hit p.live x+tally U x=1 := by
  obtain ⟨R,n,v⟩ := Stripehead.remove (L:=P.keys) P.box p.distinct
    (fun x _ => P.all x)
  obtain ⟨V,m,u⟩ := p.cut
  refine ⟨V++R.map P.box,?_,?_⟩
  · rw [List.length_append,List.length_map]
    rw [List.length_map] at m
    rw [P.len] at n; omega
  intro x
  have t := P.tile x
  rw [v,u] at t
  rw [count_join]
  omega

end Ternary.ForkOffer
