import Ternary.SorrelBranchDesign

/-! Exact cost of the mixed fee plan. -/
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
theorem amount (x : Face n) :
    product (design x) shrink=(3*shrinkage)^count x*bulk^loose x := by
  induction n with
  | zero => rw [count,loose,Rat.pow_zero,Rat.pow_zero,Rat.one_mul]; rfl
  | succ n ih =>
    rw [product,design,count,loose]
    cases h : x.1 with
    | none =>
      simp only [rateNone,ih,Option.isNone,ite_true,Nat.zero_add,Rat.pow_succ]
      grind
    | some a =>
      simp only [rateSome,ih,Option.isNone,Bool.false_eq_true,ite_false,Nat.one_add,
        Rat.pow_succ]
      grind

end Ternary.SorrelBranch
