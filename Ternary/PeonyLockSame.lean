import Ternary.PeonyLockDouble

/-! Two inner errors restore the pivot. -/
namespace Ternary.PeonyLock
open Cycle Lift
set_option maxHeartbeats 22310000
set_option maxRecDepth 22316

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
open PeonyHeld
open PeonyCode
theorem pivot_same (h : Model X p R B D) (a : x∈X)
    (u : ∀ s∈R++B, s x=(test q s == test r s)) (b : q∈R) (c : r∈R) :
    p x=true := by
  rw [h.1.pivot x a,toggle (parts h).1 (fun _ e => u _ (List.mem_append_left _ e)),
    present.mpr b,present.mpr c]
  rfl

end Ternary.PeonyLock
