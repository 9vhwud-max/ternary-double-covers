import Ternary.SorrelAxisPrice

/-! Passing to a positive product. -/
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
def outer (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat) :=
  tot (pairs L) (fun e => dist I w base e^3*sample I L w f e)

theorem signed (I : List α) (w : Code ι α) (f : ι → Rat)
    {g : ι×ι → Rat} (u : ∀ e∈pairs L, Bound (g e) 1) :
    Bound (SorrelTilt.full I L w f g) (outer I L w f) := by
  apply (SorrelTilt.dominate I w f u).weaken
  apply SorrelSum.mono
  intro e _
  exact Rat.mul_le_mul_of_nonneg_right (SorrelAxis.cover I w e) (SorrelUniform.pos _)

end Ternary.SorrelProjection
