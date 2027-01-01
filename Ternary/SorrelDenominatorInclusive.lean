import Ternary.SorrelDenominatorPowers

/-! A signed estimate before deleting coincidences. -/
namespace Ternary.SorrelDenominator
open Cycle Lift
set_option maxHeartbeats 14040000
set_option maxRecDepth 14046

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
open SorrelPhase (atom dot)
variable [DecidableEq ι]
open SorrelWalsh (W off edge)

open SorrelPanel (half halves)
open SorrelShape (mass)
open SorrelUniform (mag sample)
open SorrelTilt (dist)
open SorrelAxis (base chip rate)
theorem fullBound (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) {g : ι×ι → Rat} (u : ∀ e∈pairs L, Bound (g e) 1) :
    Bound (SorrelTilt.full I L w f g) (5*rate^I.length) := by
  apply Bound.fromFourth (Rat.mul_nonneg (by decide) (Rat.pow_nonneg SorrelAxis.pos))
  exact Rat.le_trans ((SorrelProjection.signed I w f u).power 4).2
    (Rat.le_trans (SorrelProjection.holder h d p) (estimate _))

end Ternary.SorrelDenominator
