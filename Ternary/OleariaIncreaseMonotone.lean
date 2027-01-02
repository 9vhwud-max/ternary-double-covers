import Ternary.OleariaRetainTail

/-! Every pinned position persists under sublist extension. -/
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
theorem monotone (s : P.Sublist Q) (X : List α) : pins X P≤pins X Q := by
  induction s generalizing X with
  | slnil => exact Nat.le_refl _
  | cons p _ ih => exact Nat.le_trans (ih _) (extra X p _)
  | cons_cons p e ih =>
    rw [pins,pins]
    exact Nat.add_le_add (stronger (fun _ u => u) e.subset p) (ih _)

end Ternary.OleariaIncrease
