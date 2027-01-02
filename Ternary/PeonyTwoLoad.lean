import Ternary.PeonyTwoSize

/-! Bound total arm and leg lengths with occurrence weights. -/
namespace Ternary.PeonyTwo
open Cycle Lift
set_option maxHeartbeats 22350000
set_option maxRecDepth 22356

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
theorem load (h : Model X p R B D) :
    total D (fun d => d.leg.length)≤B.length ∧
    total D (fun d => d.arm.length)≤2*R.length := by
  obtain ⟨a,b,_⟩ := parts h
  constructor
  · have e := bound B (fun q => (legs D q).length) (fun _ w => one h w)
    rw [Nat.one_mul] at e
    refine Nat.le_trans (Nat.le_of_eq ?_) e
    unfold legs
    rw [← exchange D B (fun d => has d.leg)]
    exact same_total _ _ _ (fun d w => by rw [submask b (h.2 d w).2.1])
  have e := bound R (fun q => (arms D q).length) (fun _ w => at_most_two h w)
  refine Nat.le_trans (Nat.le_of_eq ?_) e
  unfold arms
  rw [← exchange D R (fun d => has d.arm)]
  exact same_total _ _ _ (fun d w => by rw [submask a (h.2 d w).1])

end Ternary.PeonyTwo
