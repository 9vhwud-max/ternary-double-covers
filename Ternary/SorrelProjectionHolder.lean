import Ternary.SorrelProjectionDomination

/-! A separated power bound for the signed sum. -/
namespace Ternary.SorrelProjection
open Cycle Lift
set_option maxHeartbeats 14030000
set_option maxRecDepth 14036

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
theorem holder (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) :
    outer I L w f^4 ≤ (2*(1+chip)^I.length)^3*(48*9^I.length) := by
  apply Rat.le_trans (SorrelAverage.fourth (pairs L) (dist I w base) (sample I L w f))
  have s := SorrelAxis.price h d
  have t := SorrelUniform.simpleNorm h d p
  have a := SorrelSum.nonneg (L:=pairs L)
    (fun e _ => SorrelUniform.fourthNN (dist I w base e))
  have b := SorrelSum.nonneg (L:=pairs L)
    (fun e _ => SorrelUniform.fourthNN (sample I L w f e))
  exact mulLe (powerLe a s 3) t b (Rat.pow_nonneg (Rat.le_trans a s))

end Ternary.SorrelProjection
