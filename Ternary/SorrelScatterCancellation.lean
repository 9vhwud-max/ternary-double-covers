import Ternary.SorrelScatterSplit

/-! An explicit exponential saving against nine quarters. -/
namespace Ternary.SorrelScatter
open Cycle Lift
set_option maxHeartbeats 14070000
set_option maxRecDepth 14076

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
open SorrelWeight (correction)
theorem cancel (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) {g : ι×ι → Rat} (u : ∀ e∈pairs L, Bound (g e) 1) :
    Bound (signed I L w f g) (9*rate^I.length) := by
  rw [split I w d,Rat.sub_eq_add_neg,show 9*rate^I.length=5*rate^I.length+4*rate^I.length by grind]
  exact (SorrelDenominator.fullBound h d p u).add (SorrelWeight.cost h d p u).neg

end Ternary.SorrelScatter
