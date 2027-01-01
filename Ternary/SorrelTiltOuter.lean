import Ternary.SorrelTiltFull

/-! Arbitrary bounded coefficients on pairs. -/
namespace Ternary.SorrelTilt
open Cycle Lift
set_option maxHeartbeats 14010000
set_option maxRecDepth 14016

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
def dist (I : List α) (w : Code ι α) (r : Rat) (e : ι×ι) :=
  kernel I (w e.1) (w e.2) r

def full (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat)
    (g : ι×ι → Rat) :=
  tot (pairs L) (fun e => dist I w half e*(g e*total I L w f e))

theorem dominate (I : List α) (w : Code ι α) (f : ι → Rat)
    {g : ι×ι → Rat} (u : ∀ e∈pairs L, Bound (g e) 1) :
    Bound (full I L w f g) (tot (pairs L) (fun e =>
      dist I w half e*sample I L w f e)) := by
  apply SorrelSum.signed
  intro e t
  have j : 0≤dist I w half e := SorrelSeries.nonneg _ _ _ SorrelPanel.positive
  simpa only [Rat.one_mul] using
    (Bound.nonneg j).mul ((u e t).mul (limit I L w f e))

end Ternary.SorrelTilt
