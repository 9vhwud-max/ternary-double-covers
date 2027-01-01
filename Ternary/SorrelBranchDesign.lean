import Ternary.SorrelForceAveraging

/-! Different fees on sampled and unrestricted directions. -/
namespace Ternary.SorrelBranch
open Cycle Lift
set_option maxHeartbeats 15030000
set_option maxRecDepth 15036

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
def row (t : Symbol) : Fee :=
  fun u => if u.isNone then (if t.isNone then 1 else 0) else half

def design : {n : Nat} → Face n → Plan n
  | 0,_ => ()
  | _+1,x => (row x.1,design x.2)

theorem goodRow (t u : Symbol) : 0≤row t u := by
  cases t <;> cases u <;> simp only [row,Option.isNone,ite_true,Bool.false_eq_true,ite_false] <;> decide +kernel

theorem good (x : Face n) : Positive (design x) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Positive,design]
    exact ⟨goodRow _,ih _⟩

theorem rateNone : rate (row none) shrink=3*shrinkage := by decide +kernel
theorem rateSome (a : Letter) : rate (row (some a)) shrink=bulk := by
  change rate (row (some 0)) shrink=bulk
  decide +kernel

end Ternary.SorrelBranch
