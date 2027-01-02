import Ternary.OleariaSkipMove

/-! Count the unused tests already forced by a selection. -/
namespace Ternary.OleariaSkip
open Cycle Lift
set_option maxHeartbeats 21360000
set_option maxRecDepth 21366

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
def waiting (X : List α) (S : List (α → Bool)) (R : List (α → Bool)) :=
  (R.map (held X S)).sum

theorem first_unused (X : List α) (S R : List (α → Bool)) (p : α → Bool) :
    waiting X S (p::R)=held X S p + waiting X S R := rfl

end Ternary.OleariaSkip
