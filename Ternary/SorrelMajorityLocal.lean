import Ternary.SorrelBranchRate

/-! Evaluating the two types of axes. -/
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
theorem localId (t : Symbol) (s : Side) :
    fee (row t) s=((if t.isNone then size s else 1:Nat):Rat)*half^thin s := by
  cases s with
  | one a =>
    rw [SorrelTotal.one]
    simp [row,SorrelUnion.size,thin]
  | omitOne a =>
    rw [SorrelTotal.pair]
    cases t <;> simp only [row,SorrelScale.cash,Option.isNone,ite_true,Bool.false_eq_true,
      ite_false,SorrelUnion.size,thin] <;> decide +kernel

theorem value (x : Face n) (b : Box n) :
    load (design x) b=(extent x b:Rat)*half^singles b := by
  induction n with
  | zero => rw [extent,singles,Rat.pow_zero,Rat.mul_one]; rfl
  | succ n ih =>
    rw [load,design,extent,singles,Rat.natCast_mul,pAdd,localId,ih]
    grind

end Ternary.SorrelMajority
