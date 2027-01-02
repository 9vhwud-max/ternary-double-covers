import Ternary.PeonyTurnTwo

/-! The two parts of the free basis are disjoint. -/
namespace Ternary.PeonyGatepost
open Cycle Lift
set_option maxHeartbeats 22270000
set_option maxRecDepth 22276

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
theorem parts (h : Model X p R B D) :
    R.Nodup ∧ B.Nodup ∧ ∀ q∈R, q∉B := by
  obtain ⟨r,b,w⟩ := List.nodup_append.mp (PeonyWings.unique h.1.fair h.1.safe.pos)
  exact ⟨r,b,fun q u v => w q u q v rfl⟩

end Ternary.PeonyGatepost
