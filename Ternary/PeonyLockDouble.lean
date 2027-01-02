import Ternary.PeonyCodeTwo

/-! The residual answer to two errors is an exclusive or. -/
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
theorem double_bit (h : Model X p R B D) (a : x∈X)
    (u : ∀ s∈R++B, s x=(test q s == test r s)) (w : d∈D) :
    d.out x=(has (d.arm++d.leg) q != has (d.arm++d.leg) r) := by
  obtain ⟨l,v,t⟩ := h.2 d w
  have n := (PeonyWings.unique h.1.fair h.1.safe.pos).sublist (l.append v)
  rw [t _ a,negative h w,toggle n (fun s e => u s ((l.append v).subset e))]
  cases has (d.arm++d.leg) q <;> cases has (d.arm++d.leg) r <;> rfl

end Ternary.PeonyLock
