import Ternary.OleariaFilterRow

/-! Recognize an extra test holding throughout the selected rows. -/
namespace Ternary.OleariaHold
open Cycle Lift
set_option maxHeartbeats 21250000
set_option maxRecDepth 21256

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
def held (X : List α) (P : List (α → Bool)) (p : α → Bool) :=
  ((keep X P).all p).toNat

theorem holds : held X P p=1 ↔ ∀ x∈keep X P, p x=true := by
  rw [←List.all_eq_true]
  unfold held
  cases (keep X P).all p <;> decide

theorem bit (X : List α) (P : List (α → Bool)) (p : α → Bool) :
    held X P p=0 ∨ held X P p=1 := by
  unfold held
  cases (keep X P).all p <;> decide

end Ternary.OleariaHold
