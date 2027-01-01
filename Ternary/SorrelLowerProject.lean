import Ternary.SorrelLowerCancel

/-! Exponential moment for all boxes meeting a section. -/
namespace Ternary.SorrelLower
open Cycle Lift
set_option maxHeartbeats 15050000
set_option maxRecDepth 15056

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
theorem projected (h : Double A) (x : Face n) :
    leak*2^stages (count x)*avg (visits A x)≤2*bulk^loose x := by
  have q := Rat.mul_le_mul_of_nonneg_left (normalize h x)
    (show (0:Rat)≤2^stages (count x) from Rat.pow_nonneg (by decide))
  have w := Rat.mul_le_mul_of_nonneg_right (SorrelOpener.normalize (count x))
    (Rat.le_of_lt (Rat.pow_pos (n:=loose x) bulkPos))
  grind

end Ternary.SorrelLower
