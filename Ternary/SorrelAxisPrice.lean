import Ternary.SorrelAxisConstants

/-! Cubic majorant and quartic mass. -/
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
omit [DecidableEq ι] in
theorem cover (I : List α) (w : Code ι α) (e : ι×ι) :
    dist I w half e ≤ dist I w base e^3 := by
  unfold dist
  rw [←SorrelSeries.power]
  exact SorrelSeries.mono _ _ _ SorrelPanel.positive start

theorem price (h : Sep I w L) (d : L.Nodup) :
    tot (pairs L) (fun e => dist I w base e^4) ≤ 2*(1+chip)^I.length := by
  have p := SorrelUniform.fourthNN base
  apply Rat.le_trans (b:=mass I w L chip)
  · apply SorrelSum.mono
    intro e _
    unfold dist
    rw [←SorrelSeries.power]
    exact SorrelSeries.mono _ _ _ p fourth
  exact SorrelShape.short h d (Rat.le_trans p fourth) cheap

end Ternary.SorrelAxis
