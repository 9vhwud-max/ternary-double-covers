import Ternary.PeonyThreeNear

/-! Exchange two sums with a third index fixed. -/
namespace Ternary.PeonyThree
open Cycle Lift
set_option maxHeartbeats 22360000
set_option maxRecDepth 22366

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
open PeonyLock
open PeonySale
open PeonyBills
open PeonyRate
open PeonyTwo
theorem swap_total {β γ : Type} (A : List β) (C : List γ) (f : β → γ → Nat) :
    total A (fun b => total C (f b))=total C (fun c => total A (fun b => f b c)) := by
  induction A with
  | nil =>
    induction C with
    | nil => rfl
    | cons c C ih => simp only [total_cons,total_nil,Nat.zero_add] at ih ⊢;exact ih
  | cons b A ih =>
    rw [total_cons,ih,←PeonyRate.add]
    apply same_total
    intro c _
    exact (total_cons b A (fun z => f z c)).symm

end Ternary.PeonyThree
