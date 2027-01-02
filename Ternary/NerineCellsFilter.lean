import Ternary.NerineCellsOccurrence

/-! Compute the cell as a single filter including all copies. -/
namespace Ternary.NerineCells
open Cycle Lift
set_option maxHeartbeats 21050000
set_option maxRecDepth 21056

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
theorem as_filter (X : List α) (P : List (α → Bool)) (x : α) :
    cell X P x=X.filter (fun y => P.all (fun p => p y == p x)) := by
  induction P generalizing X with
  | nil => simp [cell,fibre,keep]
           exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons p P ih =>
    rw [head,ih,List.filter_filter]
    exact List.filter_congr (fun y _ => by simp only [List.all_cons,selectBit];exact Bool.and_comm _ _)

end Ternary.NerineCells
