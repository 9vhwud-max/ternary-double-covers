import Ternary.PeonySaleSeparate

/-! Any two inner incidence rows have distance at most two. -/
namespace Ternary.PeonySale
open Cycle Lift
set_option maxHeartbeats 22320000
set_option maxRecDepth 22326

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
theorem distance (h : Model X p R B D) (b : q∈R) (c : r∈R) :
    (splits D q r).length≤2 := by
  obtain ⟨x,a,u⟩ := realize h.1.fair h.1.safe.pos (fun s => test q s == test r s)
  have w := balance h a
  have t := PeonyTurn.two (PeonyWings.unique h.1.fair h.1.safe.pos) u
  rw [separate h a u b c,pivot_same h a u b c] at w
  change (splits D q r).length+1≤_ at w
  omega

end Ternary.PeonySale
