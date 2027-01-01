import Ternary.SorrelMajorityMean

/-! Cancelling the sampled volume. -/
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
theorem normalize (h : Double A) (x : Face n) :
    leak*avg (visits A x)≤2*shrinkage^count x*bulk^loose x := by
  have q := SorrelConstant.tensor h (SorrelBranch.good x)
  rw [←SorrelMajority.mean,SorrelBranch.amount,mulP] at q
  apply Rat.le_of_mul_le_mul_left (c:=(3:Rat)^count x) _ (Rat.pow_pos (by decide))
  grind

end Ternary.SorrelLower
