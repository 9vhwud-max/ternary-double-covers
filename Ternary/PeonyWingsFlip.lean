import Ternary.PeonyWingsIndependent

/-! A test which disagrees on only one basis direction. -/
namespace Ternary.PeonyWings
open Cycle Lift
set_option maxHeartbeats 22240000
set_option maxRecDepth 22246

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
noncomputable def test (p q : α → Bool) : Bool :=
  open Classical in if p=q then false else true

noncomputable def has (P : List (α → Bool)) (q : α → Bool) : Bool :=
  open Classical in if q∈P then true else false

theorem absent : has P q=false ↔ q∉P := by simp [has]
theorem present : has P q=true ↔ q∈P := by simp [has]

end Ternary.PeonyWings
