import Ternary.NerineCommonEqual

/-! Equal multiplicities survive conditioning on a positive answer. -/
namespace Ternary.NerineCommon
open Cycle Lift
set_option maxHeartbeats 21090000
set_option maxRecDepth 21096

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
open NerineRealize
open NerineStable
open NerineFibre
theorem restrict_positive (i : EvenCells X (p::P)) : EvenCells (X.filter p) P := by
  intro R s x a y b
  obtain ⟨ax,v⟩ := List.mem_filter.mp a
  obtain ⟨by',u⟩ := List.mem_filter.mp b
  have t := i _ (s.cons_cons p) x ax y by'
  rwa [head,head,v,u,select_true] at t

end Ternary.NerineCommon
