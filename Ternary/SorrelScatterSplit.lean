import Ternary.SorrelWeightRate

/-! The signed sum over ordered triples of distinct occurrences. -/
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
def signed (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat)
    (g : ι×ι → Rat) :=
  tot (pairs L) (fun e => dist I w half e*(g e*freshSum I L w f e))

theorem split (I : List α) (w : Code ι α) (d : L.Nodup) (f : ι → Rat) (g : ι×ι → Rat) :
    signed I L w f g=SorrelTilt.full I L w f g-correction I L w f g := by
  unfold signed SorrelTilt.full correction
  rw [←SorrelSum.minus]
  apply SorrelSum.same
  intro e t
  rw [SorrelHolder.erase d t]
  grind

end Ternary.SorrelScatter
