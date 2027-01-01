import Ternary.SorrelClipCancel

/-! Explicit price of the entire signed band. -/
namespace Ternary.SorrelClip
open Cycle Lift
set_option maxHeartbeats 14620000
set_option maxRecDepth 14626

variable {a b c d x Y X : Rat} {m n j r t : Nat}
open SorrelOrder
open SorrelColumn
open SorrelScalar (Bound)
open SorrelPanel (half halves)
open SorrelSigned (cap capPos capLe)
open SorrelSupply (bulk tar bud)
open SorrelMetrics (Fit)
open SorrelBounds (lower upper limit block)
open SorrelCost (root above small)
open SorrelFlat (near step Span)
open SorrelDiagonal (diagRadius)
open SorrelPolynomial (leftRate rightRate)

open SorrelStone (pace)
theorem charge (h : 0<n) (m : Nat) :
    (9:Rat)^(96*m)*bud n (step n^m)≤
      9*bulk^n*(step n^m)^n*pace^m := by
  have p : 0<step n^m := by have := pOne (SorrelFlat.stepOne h) m; grind
  have z := Rat.mul_le_mul_of_nonneg_right (SorrelShifted.cover h m)
    (SorrelSupply.budget n p)
  rw [Rat.mul_assoc _ (pace^m),Rat.mul_comm (pace^m),←Rat.mul_assoc _ _ (pace^m),
      remove p] at z
  exact z

end Ternary.SorrelClip
