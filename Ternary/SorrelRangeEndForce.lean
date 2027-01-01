import Ternary.SorrelLowerProject

/-! A single visit enforces the global singleton cutoff. -/
namespace Ternary.SorrelRangeEnd
open Cycle Lift
set_option maxHeartbeats 15060000
set_option maxRecDepth 15066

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
theorem cost (A : List (Box n)) (x : Face n) (y z : Point n)
    {b : Box n} (p : b∈A) (t : hit b (covers x y z)=1) :
    half^singles b≤visits A x y := by
  have v := SorrelCore.entry p
    (f:=fun b => half^singles b*(seen x y b:Rat))
    (fun b => Rat.mul_nonneg (Rat.pow_nonneg SorrelPanel.positive) Rat.natCast_nonneg)
  rw [SorrelRank.useHit x y z b t,show ((1:Nat):Rat)=1 by decide,Rat.mul_one] at v
  exact v

theorem force (A : List (Box n)) (x : Face n) (y : Point n)
    (k : 2^j*visits A x y<1) :
    ∀ z, ∀ b∈A, hit b (covers x y z)=1 → j<singles b := by
  intro z b p q
  by_cases u : singles b≤j
  · have s := Rat.mul_le_mul_of_nonneg_left (cost A x y z p q)
      (show (0:Rat)≤2^j from Rat.pow_nonneg (by decide))
    have t := SorrelFloor.singleBound u
    grind
  omega

end Ternary.SorrelRangeEnd
