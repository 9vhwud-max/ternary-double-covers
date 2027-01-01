import Ternary.SorrelWeightRefund

/-! Absorbing the two coincidences below the target base. -/
namespace Ternary.SorrelWeight
open Cycle Lift
set_option maxHeartbeats 14060000
set_option maxRecDepth 14066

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
open SorrelTilt (total)
open SorrelHolder (freshSum)
theorem cost (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) {g : ι×ι → Rat} (u : ∀ e∈pairs L, Bound (g e) 1) :
    Bound (correction I L w f g) (4*rate^I.length) := by
  have r := SorrelCap.middle h d
  have k := SorrelCap.simple h d
  have s := powerLe (Rat.add_nonneg (by decide) SorrelPanel.positive)
    SorrelAxis.above I.length
  apply (refund I w p u).weaken
  grind

end Ternary.SorrelWeight
