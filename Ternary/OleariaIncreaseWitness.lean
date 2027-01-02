import Ternary.OleariaIncreaseMonotone

/-! A fully pinned short list forces as many pins in the larger list. -/
namespace Ternary.OleariaIncrease
open Cycle Lift
set_option maxHeartbeats 21280000
set_option maxRecDepth 21286

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
open OleariaRetain
theorem witness (s : P.Sublist Q) (t : pins X P=P.length) :
    P.length≤pins X Q := by
  rw [←t]
  exact monotone s X

end Ternary.OleariaIncrease
