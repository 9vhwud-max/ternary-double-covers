import Ternary.OleariaHoldGate

/-! Further tests or fewer observations preserve a forced answer. -/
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
theorem stronger (e : X ⊆ Y) (u : P ⊆ Q) (p : α → Bool) :
    held Y P p ≤ held X Q p := by
  rcases bit Y P p with r | r
  · rw [r];exact Nat.zero_le _
  have h := holds.mp r
  have v : held X Q p=1 :=
    holds.mpr (fun z hz => h z (rows e (shrink u hz)))
  rw [r,v]
  exact Nat.le_refl _

end Ternary.OleariaHold
