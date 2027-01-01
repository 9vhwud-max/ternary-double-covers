import Ternary.SorrelProjectionHolder

/-! Exact comparison after raising to the fourth power. -/
namespace Ternary.SorrelDenominator
open Cycle Lift
set_option maxHeartbeats 14040000
set_option maxRecDepth 14046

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
theorem estimate (n : Nat) :
    (2*(1+chip)^n)^3*(48*9^n) ≤ (5*rate^n)^4 := by
  have a : 0≤(1+chip)^3*9 :=
    Rat.mul_nonneg (Rat.pow_nonneg SorrelAxis.fee) (by decide)
  have v : 0≤(5:Rat)^4 := Rat.pow_nonneg (by decide)
  have t := mulLe (by decide +kernel : (384:Rat)≤5^4)
    (powerLe a SorrelAxis.small n) (Rat.pow_nonneg a) v
  rw [mulP ((1+chip)^3) 9 n,←pMul,←pMul rate,Nat.mul_comm 3 n,Nat.mul_comm 4 n,
    pMul (1+chip) n,pMul rate n] at t
  rw [mulP _ _ 3,mulP _ _ 4]
  grind

end Ternary.SorrelDenominator
