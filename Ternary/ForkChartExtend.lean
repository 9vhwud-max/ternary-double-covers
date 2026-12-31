import Ternary.ForkChartTrade

/-! Permute the outputs and attach an unchanged exterior. -/
namespace Ternary.ForkChart
open Cycle Lift
set_option maxHeartbeats 9240000
set_option maxRecDepth 9246

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
theorem exchange {a : Box t} {E S W : List (Box t)}
    (p : Trade a E S) (n : W.length=S.length)
    (v : ∀ x, tally W x=tally S x) : Trade a E W := by
  obtain ⟨M,r,s⟩ := p
  exact ⟨M,by rw [n]; exact r,fun x => by rw [v]; exact s x⟩

theorem right {a : Box t} {E S : List (Box t)} (p : Trade a E S) (c : Box r) :
    Trade (glue a c) (prod E [c]) (prod S [c]) := by
  obtain ⟨M,n,g⟩ := p
  refine ⟨prod M [c],?_,?_⟩
  · simpa only [ForkBoard.size,List.length_singleton,Nat.mul_one] using n
  intro x
  simp only [ForkBoard.amount,Greyshrike.tally_one,glue_hit,←Nat.mul_assoc,←Nat.add_mul,g]

end Ternary.ForkChart
