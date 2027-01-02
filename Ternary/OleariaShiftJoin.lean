import Ternary.OleariaTriggerMinimum

/-! Split a list of selected tests into consecutive groups. -/
namespace Ternary.OleariaShift
open Cycle Lift
set_option maxHeartbeats 21330000
set_option maxRecDepth 21336

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
open OleariaRetain
open OleariaIncrease
open OleariaMinimal
open OleariaDelete
open OleariaFull
open OleariaTrigger
theorem joined (X : List α) (P Q : List (α → Bool)) :
    keep X (P++Q)=keep (keep X P) Q := by
  induction P generalizing X with
  | nil => rfl
  | cons p P ih => exact ih (X.filter p)

end Ternary.OleariaShift
