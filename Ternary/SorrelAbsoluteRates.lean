import Ternary.SorrelCancelCost

/-! A rational density scale and a longer radius. -/
namespace Ternary.SorrelAbsolute
open Cycle Lift
set_option maxHeartbeats 14100000
set_option maxRecDepth 14106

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
def rho : Rat := 187/125
def radius : Rat := 94/187
def gain : Rat := 188/187
def matchRate : Rat := SorrelRestrict.mean radius

theorem rhoBig : 1≤rho := by decide +kernel
theorem gainBig : 1≤gain := by decide +kernel
theorem gainPos : 0<gain := by decide +kernel
theorem radStart : 0≤radius := by decide +kernel
theorem radEnd : radius≤1 := by decide +kernel
theorem scaled : gain*half=radius := by decide +kernel
theorem inverse : rho*matchRate=1 := by decide +kernel
theorem nonneg : 0≤matchRate := by decide +kernel
theorem improve : rate*gain≤rho^3*matchRate := by decide +kernel
theorem strict : 2*rho<3 := by decide +kernel

end Ternary.SorrelAbsolute
