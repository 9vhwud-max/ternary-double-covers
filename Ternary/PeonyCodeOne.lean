import Ternary.PeonyHeldArm

/-! An exterior free bit belongs to at most one leg. -/
namespace Ternary.PeonyCode
open Cycle Lift
set_option maxHeartbeats 22300000
set_option maxRecDepth 22306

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
theorem one (h : Model X p R B D) (b : q∈B) : (legs D q).length≤1 := by
  obtain ⟨x,a,u⟩ := realize h.1.fair h.1.safe.pos (test q)
  have w := balance h a
  have t := avoid (PeonyWings.unique h.1.fair h.1.safe.pos) u
  rw [leg h a u b,pivot_bit h a u,absent.mpr (outside h b)] at w
  change (legs D q).length+1≤_ at w
  omega

end Ternary.PeonyCode
