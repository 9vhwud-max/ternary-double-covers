import Ternary.SorrelPowersPay

/-! Excluding sparse boxes throughout a prescribed-dimensional section. -/
namespace Ternary.SorrelFamily
open Cycle Lift
set_option maxHeartbeats 15080000
set_option maxRecDepth 15086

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
theorem cube (h : Double A) (x : Face n)
    (u : 24*loose x≤41*m) (p : j+m+2≤stages (count x)) :
    ∃ y, ∀ z, ∀ b∈A, hit b (covers x y z)=1 → j<singles b :=
  SorrelRangeEnd.subcube h x (SorrelPowers.pay u p)

end Ternary.SorrelFamily
