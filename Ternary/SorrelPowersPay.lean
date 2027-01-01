import Ternary.SorrelPowersRatio

/-! An integer test for the projected threshold. -/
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
theorem pay (u : 24*r≤41*m) (w : j+m+2≤k) :
    2*2^j*bulk^r<leak*2^k := by
  have t := Rat.mul_le_mul_of_nonneg_left (block u)
    (show (0:Rat)≤2*2^j from Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by decide)))
  have z := pMono (a:=(2:Rat)) (by decide) w
  rw [pAdd,pAdd] at z
  have q := Rat.mul_le_mul_of_nonneg_left z (Rat.le_of_lt SorrelStep.positive)
  have c := Rat.mul_lt_mul_of_pos_right (show 2<leak*(2:Rat)^2 by decide +kernel)
    (Rat.mul_pos (Rat.pow_pos (n:=j) (by decide : (0:Rat)<2))
      (Rat.pow_pos (n:=m) (by decide : (0:Rat)<2)))
  grind

end Ternary.SorrelPowers
