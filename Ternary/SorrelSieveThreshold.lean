import Ternary.SorrelAbsoluteBridge

/-! A cubic lower bound above the density scale. -/
namespace Ternary.SorrelSieve
open Cycle Lift
set_option maxHeartbeats 14110000
set_option maxRecDepth 14116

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
open SorrelAbsolute (rho gain matchRate)
open SorrelCancel (cost)
theorem floor (h : 4*rho^n≤a) : 4≤a := by
  have u := pOne SorrelAbsolute.rhoBig n
  grind

theorem spare (h : 4*rho^n≤a) : 3≤a*matchRate^n-1 := by
  have p := Rat.mul_le_mul_of_nonneg_right h
    (Rat.pow_nonneg (n:=n) SorrelAbsolute.nonneg)
  rw [Rat.mul_assoc,←mulP,SorrelAbsolute.inverse,oneP] at p
  grind

theorem rateSq : rate*gain≤rho^2 := by decide +kernel

theorem product (h : 4*rho^n≤a) :
    24*rate^n*gain^n ≤ (a-2)*(a*(a*matchRate^n-1)) := by
  have r := pOne SorrelAbsolute.rhoBig n
  have v := floor h
  have t := powerLe (Rat.mul_nonneg SorrelAxis.pos
    (Rat.le_of_lt SorrelAbsolute.gainPos)) rateSq n
  rw [mulP,←pMul,Nat.mul_comm 2 n,pMul rho n] at t
  have u := mulLe h (spare h) (by decide) (by grind)
  have s := mulLe (show 2*rho^n ≤ a-2 by grind) u (by grind) (by grind)
  grind

end Ternary.SorrelSieve
