import Ternary.PeonyDataAnswers

/-! The common cell is retained by all positive answers. -/
namespace Ternary.PeonyData
open Cycle Lift
set_option maxHeartbeats 22200000
set_option maxRecDepth 22206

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
theorem contains (h : Model X p R B D) (a : x∈X) :
    (cell X (R++B) x).length≤(keep X (yes (table p R B D) x)).length := by
  rw [as_filter,keep_filter]
  apply size_by
  intro y b v
  have g : Agree (R++B) y x := by
    intro q u
    exact beq_iff_eq.mp (List.all_eq_true.mp v q u)
  apply List.all_eq_true.mpr
  intro q w
  rw [PeonySplit.same h b a g q ((below _ _).subset w)]
  exact passed w

end Ternary.PeonyData
