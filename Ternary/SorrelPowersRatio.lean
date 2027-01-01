import Ternary.SorrelRangeEndCube

/-! Comparing powers without extracting any real roots. -/
namespace Ternary.SorrelPowers
open Cycle Lift
set_option maxHeartbeats 15070000
set_option maxRecDepth 15076

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelUnion (size thin)
open SorrelBand (Plan Positive Fee Symbol)
open SorrelPanel (half halves)
open SorrelSupply (bulk bulkPos)
open SorrelScale (product rate)
open SorrelTotal (load fee)
open SorrelConstant (total shrink)
open SorrelOpener (shrinkage)
open SorrelRank (loose singles relabel covers seen)
open SorrelForce (extent)
open SorrelBranch (design row)
open SorrelMajority (visits)
theorem reflect (p : 0<b) (u : a^(k+1)≤b^(k+1)) : a≤b := by
  by_cases h : a≤b
  · exact h
  have v := Rat.not_le.mp h
  have x := powerLe (Rat.le_of_lt p) (Rat.le_of_lt v) k
  have y := Rat.mul_lt_mul_of_pos_left v (Rat.pow_pos (n:=k) p)
  have z := Rat.mul_le_mul_of_nonneg_right x (show 0≤a by grind)
  rw [Rat.pow_succ,Rat.pow_succ] at u
  grind

theorem block (q : 24*r≤41*m) : bulk^r≤(2:Rat)^m := by
  apply reflect (k:=40) (Rat.pow_pos (by decide))
  rw [SorrelDemand.powers bulk,←pMul (2:Rat)]
  have h := powerLe (Rat.pow_nonneg (Rat.le_of_lt bulkPos))
    (show bulk^(40+1)≤(2:Rat)^24 by decide +kernel) r
  apply Rat.le_trans h
  rw [←pMul]
  exact pMono (by decide) (by omega)

end Ternary.SorrelPowers
