import Ternary.SorrelSieveThreshold

/-! A relative bound for all absolute imbalances. -/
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
theorem enough (I : List α) (w : Code ι α) (d : L.Nodup)
    (t : 4*rho^I.length≤L.length) :
    24*rate^I.length ≤ ((L.length : Rat)-2)*mass I w L half := by
  have p := floor t
  have r := Rat.mul_le_mul_of_nonneg_left (SorrelAbsolute.bridge I w d)
    (show 0≤(L.length : Rat)-2 by grind)
  apply Rat.le_of_mul_le_mul_right (c:=gain^I.length) _
    (Rat.pow_pos SorrelAbsolute.gainPos)
  rw [Rat.mul_assoc ((L.length : Rat)-2)]
  exact Rat.le_trans (product t) r

theorem fractional (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) (t : 4*rho^I.length≤L.length) :
    8*cost I L w f ≤ 3*((L.length : Rat)-2)*mass I w L half := by
  have u := enough I w d t
  have r := SorrelCancel.absolute h d p
  grind

end Ternary.SorrelSieve
