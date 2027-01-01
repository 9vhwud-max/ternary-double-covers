import Ternary.SorrelDistanceExtremes

/-! A rational absolute value. -/
namespace Ternary.SorrelUniform
open Cycle Lift
set_option maxHeartbeats 14000000
set_option maxRecDepth 14006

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
def mag (x : Rat) : Rat := if x≤0 then -x else x

theorem take (x : Rat) : Bound x (mag x) := by
  unfold mag Bound
  split <;> grind

theorem pos (x : Rat) : 0≤mag x := (take x).pos

theorem raise (x : Rat) : (mag x)^4=x^4 := by
  unfold mag
  split <;> grind

theorem fourthNN (x : Rat) : 0≤x^4 := by
  rw [show x^4=(x^2)^2 by grind]
  exact square (x^2)

end Ternary.SorrelUniform
