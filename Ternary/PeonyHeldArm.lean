import Ternary.PeonyHeldPivot

/-! An inner error detects only the arm. -/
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
noncomputable def arms (D : List (Entry α)) (q : α → Bool) :=
  D.filter (fun d => has d.arm q)

theorem arm (h : Model X p R B D) (a : x∈X)
    (u : ∀ r∈R++B, r x=test q r) (b : q∈R) :
    active D x=arms D q := by
  apply List.filter_congr
  intro d w
  have v : q∉d.leg := fun t => (parts h).2.2 q b ((h.2 d w).2.1.subset t)
  rw [mask h a u w,join,absent.mpr v,Bool.or_false]

end Ternary.PeonyHeld
