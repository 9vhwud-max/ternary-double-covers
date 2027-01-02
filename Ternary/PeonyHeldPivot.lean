import Ternary.PeonyRightLeg

/-! A basis error changes the pivot exactly on the inner block. -/
namespace Ternary.PeonyHeld
open Cycle Lift
set_option maxHeartbeats 22290000
set_option maxRecDepth 22296

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
open PeonyRoot
open PeonyOrigin
open PeonyChoose
open PeonyRest
open PeonyFeed
open PeonyExtend
open PeonyMaximal NerineCells
variable {D E F : List (Entry α)} {d e f : Entry α}
open PeonySplit
open PeonyDecode
open PeonyData
open PeonyRecovery
open PeonyTop
open PeonyCap
open PeonyWings
open PeonyFlip
open PeonyTurn
open PeonyGatepost
open PeonyRight
theorem pivot_bit (h : Model X p R B D) (a : x∈X)
    (u : ∀ r∈R++B, r x=test q r) : p x=(!has R q) := by
  rw [h.1.pivot x a]
  exact flip_code (parts h).1 (fun _ e => u _ (List.mem_append_left _ e))

end Ternary.PeonyHeld
