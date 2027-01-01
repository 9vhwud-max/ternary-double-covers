import Ternary.SorrelAbsoluteRates

/-! From long-range energy to half-weighted pairs. -/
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
theorem compare (I : List α) (x y : α → Letter) :
    kernel I x y radius ≤ kernel I x y half*gain^I.length := by
  induction I with
  | nil => simp [kernel,SorrelProduct.nil]
  | cons i I ih =>
    let t (q : Rat) := if x i=y i then 1 else q
    have p : t radius≤t half*gain := by
      unfold t
      split
      · rw [Rat.one_mul]; exact gainBig
      rw [Rat.mul_comm,scaled]
      exact Rat.le_refl
    have r := mulLe p ih (SorrelSeries.nonneg I x y radStart) (Rat.le_trans
      (show 0≤t radius by unfold t; split; decide; exact radStart) p)
    change t radius*kernel I x y radius ≤ t half*kernel I x y half*gain^(I.length+1)
    rw [Rat.pow_succ]
    grind

theorem bridge (I : List α) (w : Code ι α) (d : L.Nodup) :
    L.length*(L.length*matchRate^I.length-1)≤mass I w L half*gain^I.length := by
  refine Rat.le_trans (SorrelDistance.without I w d radStart radEnd) ?_
  unfold mass
  rw [←SorrelSum.right]
  exact SorrelSum.mono fun _ _ => compare I _ _

end Ternary.SorrelAbsolute
