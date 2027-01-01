import Ternary.SorrelGradientSigns

/-! Pair products and squared signs. -/
namespace Ternary.SorrelPhase
open Cycle Lift
set_option maxHeartbeats 13830000
set_option maxRecDepth 13836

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
open SorrelGradient (phase row sign2 sign3)
theorem sign (I : List α) (x y : α → Letter) :
    Bound (sign2 I x y) 1 := by
  unfold sign2
  induction I with
  | nil => exact Bound.nonneg (by decide : (0:Rat)≤1)
  | cons i I ih =>
    rw [SorrelProduct.cons]
    simpa only [Rat.mul_one] using
      (SorrelGradient.bound (some (x i)) (some (y i))).mul ih

theorem rowSq (I : List α) (x : α → Letter) (v : List Slot) :
    row I x v*row I x v=1 := by
  unfold row
  induction I generalizing v with
  | nil => simp [across]
  | cons i I ih =>
    cases v with
    | nil => simp [across]
    | cons t v =>
      rw [across]
      have h := SorrelGradient.squareOne (some (x i)) t
      have p := ih v
      grind

def atom (I : List α) (w : Code ι α) (e : ι×ι) :=
  across (fun i => phase (label (w e.1 i) (w e.2 i))) I

theorem linear (I : List α) (w : Code ι α) (e : ι×ι) (v : List Slot) :
    row I (w e.1) v*row I (w e.2) v=atom I w e v := by
  unfold row atom
  rw [← SorrelSeries.twice]
  simp only [SorrelGradient.add]

end Ternary.SorrelPhase
