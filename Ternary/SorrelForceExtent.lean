import Ternary.SorrelRankHit

/-! Projected volume in just the sampled directions. -/
namespace Ternary.SorrelForce
open Cycle Lift
set_option maxHeartbeats 15020000
set_option maxRecDepth 15026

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
def extent : {n : Nat} → Face n → Box n → Nat
  | 0,_,_ => 1
  | _+1,x,b => (if x.1.isNone then size b.1 else 1)*extent x.2 b.2

theorem free (z : Rat) : third*(z+z+z)=z := by
  calc
    _ = 3*third*z := by grind
    _ = _ := by rw [thirds,Rat.one_mul]

end Ternary.SorrelForce
