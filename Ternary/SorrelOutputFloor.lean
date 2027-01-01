import Ternary.SorrelOutputPolynomials

/-! A diagonal-free lower estimate at the empty subset. -/
namespace Ternary.SorrelOutput
open Cycle Lift
set_option maxHeartbeats 14290000
set_option maxRecDepth 14296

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

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelLift (twist side localQ)
open SorrelRim (whole)
open SorrelShape (mass)
open SorrelTravel (tri Pay)
open SorrelThin (flux)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelGenerator (score)
variable [DecidableEq ι]
theorem constant (I : List α) (w : Code ι α) (L : List ι) (b : Rat) :
    mass I w L (b*half)^2≤L.length*P I w L b (emptySet I.length) := by
  rw [←pairsSum]
  exact SorrelAverage.mean L (fun x => tot L (row I w b (emptySet I.length) x))

theorem floor (I : List α) (w : Code ι α) (d : L.Nodup) (y : 0≤b*half) (z : b*half≤1)
    (h : 1≤L.length*(SorrelRestrict.mean (b*half))^I.length) :
    (L.length*(L.length*(SorrelRestrict.mean (b*half))^I.length-1))^2 ≤
      L.length*P I w L b (emptySet I.length) := by
  have a := SorrelDistance.without I w d y z
  apply Rat.le_trans _ (constant I w L b)
  exact powerLe (Rat.mul_nonneg Rat.natCast_nonneg
    ((Rat.le_iff_sub_nonneg _ _).mp h)) a 2

end Ternary.SorrelOutput
