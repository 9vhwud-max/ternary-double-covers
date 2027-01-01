import Ternary.SorrelGapSecond

/-! Amplification by geometric tilting. -/
namespace Ternary.SorrelShifted
open Cycle Lift
set_option maxHeartbeats 14610000
set_option maxRecDepth 14616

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
theorem amp (h : 0<n) (m : Nat) : (2^192)^m≤(step n^m)^n := by
  rw [SorrelDemand.powers (step n)]
  exact powerLe (Rat.pow_nonneg (by decide)) (SorrelFlat.raised h) _

theorem space (h : 0<n) (m : Nat) : 16^(96*m)≤((step n^m)^n)^2 := by
  apply Rat.le_trans _ (powerLe (Rat.pow_nonneg (Rat.pow_nonneg (by decide))) (amp h m) 2)
  rw [show (16:Rat)=2^4 by decide +kernel,←pMul,←pMul,←pMul]
  exact pMono (by decide) (by omega)

end Ternary.SorrelShifted
