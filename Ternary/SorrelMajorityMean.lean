import Ternary.SorrelMajorityLocal

/-! Total weight of boxes seen by a projected point. -/
namespace Ternary.SorrelMajority
open Cycle Lift
set_option maxHeartbeats 15040000
set_option maxRecDepth 15046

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
def visits (A : List (Box n)) (x : Face n) (y : Point n) :=
  tot A (fun b => half^singles b*(seen x y b:Rat))

theorem mean (A : List (Box n)) (x : Face n) :
    3^count x*avg (visits A x)=total (design x) A := by
  unfold visits total
  rw [SorrelProfile.swap,←SorrelSum.scale]
  apply SorrelSum.same
  intro b _
  rw [SorrelProfile.scale,value,←SorrelForce.expected x b]
  grind

end Ternary.SorrelMajority
