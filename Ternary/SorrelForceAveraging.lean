import Ternary.SorrelForceExtent

/-! The probability of seeing an occurrence. -/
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
theorem expected (x : Face n) (b : Box n) :
    3^count x*avg (n:=n) (fun y => (seen x y b:Rat))=extent x b := by
  induction n with
  | zero => change (3:Rat)^0*1=1; decide +kernel
  | succ n ih =>
    rw [count,extent,Rat.natCast_mul,avg]
    cases e : x.1 with
    | none =>
      simp only [seen,e,Option.isNone,ite_true,Rat.pow_succ,Rat.natCast_mul,SorrelProfile.scale]
      rw [Rat.mul_assoc,SorrelVisual.free,←ih x.2 b.2,span]
      grind
    | some a =>
      simp only [seen,e,Option.isNone,Bool.false_eq_true,ite_false,Nat.one_mul]
      rw [free,ih,show ((1:Nat):Rat)=1 by decide,Rat.one_mul]

end Ternary.SorrelForce
