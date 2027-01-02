import Ternary.OleariaUniqueExclusive

/-! If no unused position is held the waiting count vanishes. -/
namespace Ternary.OleariaRemaining
open Cycle Lift
set_option maxHeartbeats 21380000
set_option maxRecDepth 21386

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
open OleariaShift
open OleariaLimit
open OleariaExtend
open OleariaSkip
open OleariaUnique
theorem none_held (h : ∀ p∈R, held X S p=0) : waiting X S R=0 := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    rw [first_unused,h p List.mem_cons_self,ih (fun _ v => h _ (List.mem_cons_of_mem _ v))]

end Ternary.OleariaRemaining
