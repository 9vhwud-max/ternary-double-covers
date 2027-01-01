import Ternary.SorrelFamilyInside

/-! A normalized toll for whole sections. -/
namespace Ternary.SorrelJoint
open Cycle Lift
set_option maxHeartbeats 15090000
set_option maxRecDepth 15096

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
def excess (x : Face n) (j : Nat) :=
  2*2^j*bulk^loose x*((2:Rat)^stages (count x))⁻¹

theorem test (h : Double A) (x : Face n) (j : Nat) :
    leak*avg (n:=n) (fun y => 2^j*visits A x y)≤excess x j := by
  rw [SorrelProfile.scale]
  have t := Rat.mul_le_mul_of_nonneg_left (SorrelLower.projected h x)
    (show (0:Rat)≤2^j from Rat.pow_nonneg (by decide))
  have p := Rat.pow_pos (n:=stages (count x)) (by decide : (0:Rat)<2)
  apply Rat.le_of_mul_le_mul_right _ p
  unfold excess
  rw [Rat.mul_assoc (2*2^j*bulk^loose x),
    Rat.mul_comm ((2:Rat)^stages (count x))⁻¹, cancelInv p,Rat.mul_one]
  grind

end Ternary.SorrelJoint
