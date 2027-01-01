import Ternary.SorrelTiltOuter

/-! A rational interpolation below nine quarters. -/
namespace Ternary.SorrelAxis
open Cycle Lift
set_option maxHeartbeats 14020000
set_option maxRecDepth 14026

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
def base : Rat := 79371/100000
def chip : Rat := 397/1000
def rate : Rat := 1113/500

theorem start : half≤base^3 := by decide +kernel
theorem fourth : base^4≤chip := by decide +kernel
theorem cheap : 2*chip≤1 := by decide +kernel
theorem small : (1+chip)^3*9≤rate^4 := by decide +kernel
theorem below : 4*rate<9 := by decide +kernel
theorem above : 1+half≤rate := by decide +kernel
theorem nonneg : 0≤base := by decide +kernel
theorem pos : 0≤rate := by decide +kernel
theorem fee : 0≤1+chip := by decide +kernel

end Ternary.SorrelAxis
