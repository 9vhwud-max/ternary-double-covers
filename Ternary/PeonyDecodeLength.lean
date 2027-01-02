import Ternary.PeonyDecodeKeep

/-! Compare two tests on the original list before counting. -/
namespace Ternary.PeonyDecode
open Cycle Lift
set_option maxHeartbeats 22190000
set_option maxRecDepth 22196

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
theorem size_by (X : List α) (p q : α → Bool) (a : ∀ x∈X, p x=true → q x=true) :
    (X.filter p).length≤(X.filter q).length := by
  have s : (X.filter q).filter p=X.filter p := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x t
    cases b : p x
    · rfl
    simp [a x t b]
  exact Nat.le_trans (Nat.le_of_eq (congrArg List.length s.symm)) List.filter_sublist.length_le

end Ternary.PeonyDecode
