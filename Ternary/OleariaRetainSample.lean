import Ternary.OleariaPinsTotal

/-! Thinning the sample cannot remove a pin. -/
namespace Ternary.OleariaRetain
open Cycle Lift
set_option maxHeartbeats 21270000
set_option maxRecDepth 21276

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
theorem thin (e : X ⊆ Y) (P : List (α → Bool)) : pins Y P≤pins X P := by
  induction P generalizing X Y with
  | nil => exact Nat.le_refl _
  | cons p P ih =>
    rw [pins,pins]
    exact Nat.add_le_add (stronger e (fun _ u => u) p) (ih (filter_rows e p))

end Ternary.OleariaRetain
