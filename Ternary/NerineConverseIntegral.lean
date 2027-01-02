import Ternary.NerineConversePower

/-! Uniformity on every subprojection is equivalent to divisibility. -/
namespace Ternary.NerineConverse
open Cycle Lift
set_option maxHeartbeats 21110000
set_option maxRecDepth 21116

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
open NerineCommon
open NerineDimension
theorem integral_iff : Integral X P ↔ EvenCells X P := by
  refine ⟨even,?_⟩
  intro h Q s
  by_cases a : keep X Q=[]
  · simp [bill,a]
  obtain ⟨x,e⟩ := List.exists_mem_of_ne_nil _ a
  obtain ⟨k,_,v⟩ := power (P:=Q) (X:=X) (fun _ t => h _ (t.trans s)) e
  rw [v]
  exact Nat.dvd_mul_left _ _

end Ternary.NerineConverse
