import Ternary.SorrelFourthSamples

/-! Positive and dominated setting weights. -/
namespace Ternary.SorrelCollision
open Cycle Lift
set_option maxHeartbeats 13880000
set_option maxRecDepth 13886

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)

variable {f g k : α → β → Rat} {V : List β}
theorem nonneg (I : List α) (V : List β) (p : ∀ i t, 0≤f i t) :
    0≤across f I V := by
  induction I generalizing V with
  | nil => exact (by decide : (0:Rat)≤1)
  | cons i I ih =>
    cases V with
    | nil => exact (by decide : (0:Rat)≤1)
    | cons t V => exact Rat.mul_nonneg (p i t) (ih V)

theorem mono (I : List α) (V : List β)
    (p : ∀ i t, 0≤f i t) (h : ∀ i t, f i t≤g i t) :
    across f I V ≤ across g I V := by
  induction I generalizing V with
  | nil => exact Rat.le_refl
  | cons i I ih =>
    cases V with
    | nil => exact Rat.le_refl
    | cons t V =>
      exact mulLe (h i t) (ih V) (nonneg _ _ p)
        (Rat.le_trans (p i t) (h i t))

theorem nz {u v : Rat} (h : u*v≠0) : u≠0 ∧ v≠0 := by
  constructor
  · intro t; exact h (by rw [t,Rat.zero_mul])
  intro t; exact h (by rw [t,Rat.mul_zero])

end Ternary.SorrelCollision
