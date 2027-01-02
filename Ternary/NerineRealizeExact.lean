import Ternary.NerineRealizeSame

/-! The detecting sublist has the same actual cells as the full list. -/
namespace Ternary.NerineRealize
open Cycle Lift
set_option maxHeartbeats 21060000
set_option maxRecDepth 21066

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
open NerineSplit
open NerinePaths
open NerineUniform
open NerineSupport
open NerineFault
open NerineFirst
open NerineExtreme
open NerineParity
open NerineBias
open NerineRelation
open NerineCouple
open NerineForced
open NerineExtract
open NerineBasis
open NerineCells
theorem exact_cell (h : Frame X P R) (a : x∈X) : cell X P x=cell X R x := by
  rw [as_filter,as_filter]
  apply List.filter_congr
  intro y b
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,beq_iff_eq]
  exact same h a b

end Ternary.NerineRealize
