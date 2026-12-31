import Ternary.ForkKernelZones

/-! A single residue table for all five outputs. -/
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
theorem modular : ∀ p∈arms, Modular pitch p := by
  intro p h
  simp only [arms,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ForkKernel.valid arm1 [0,2,6] rfl (by decide)
  · exact ForkKernel.valid arm2 [0,1,2,4,6,7] rfl (by decide)
  · exact ForkKernel.valid arm3 [0,1,2,4] rfl (by decide)
  · exact ForkKernel.valid arm4 [0,2,4,5,6] rfl (by decide)
  · exact ForkKernel.valid arm5 [0,4,5,6,7] rfl (by decide)

theorem seed : Stage (P:=board) (0 : Fin 8) pitch arms [] :=
  ForkStocks.start ForkBlend.centre modular (by rw [ForkKernel.outputs]; exact ForkBlend.fork)

end Ternary.ForkParts
