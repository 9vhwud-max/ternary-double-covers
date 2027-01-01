import Ternary.SorrelSliceIntegral

/-! A large enough face has less than one low incidence per point on average. -/
namespace Ternary.SorrelSlice
open Cycle Lift
set_option maxHeartbeats 14940000
set_option maxRecDepth 14946

variable {α ι : Type} {n m j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelStep (leak reserve)
open SorrelTail (price)
open SorrelError (Face count good fits put omitAt)
variable {A : List (Box n)}
open SorrelBand (Symbol Fee Plan apply4 Positive integrate)
variable {W : Plan n} {p : Fee} {a b c : Rat}
open SorrelScale (cash rate product)
open SorrelTotal (fee load)
open SorrelConstant (total shrink)
open SorrelAccumulate (localWeight plan bridge)
open SorrelUnion (singletons vol)
open SorrelControl (axis)
open SorrelGeneral (mass)
open SorrelControl (axis)
open SorrelGeneral (mass)
open SorrelPanel (half halves)
open SorrelOpener (shrinkage stages band)
open SorrelVolume (tail low)
theorem light (h : Double A) (x : Face n) (j : Nat)
    (p : j+2≤stages (count x)) : tail A x j < 3^count x := by
  have k := exactCount h x j
  have t : 2^(j+2)≤2^stages (count x) :=
    Nat.pow_le_pow_right (by decide) p
  rw [Nat.pow_add] at t
  have v := Nat.mul_le_mul_right (tail A x j) t
  rw [show 2^2=4 by decide,Nat.mul_comm (2^j) 4,Nat.mul_assoc] at v
  rw [Nat.mul_assoc 21599999999,Nat.mul_assoc 43200000000] at k
  have a : 0<2^j*3^count x := by exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  by_cases u : tail A x j < 3^count x
  · exact u
  have r := Nat.mul_le_mul_left (2^j) (Nat.le_of_not_gt u)
  omega

end Ternary.SorrelSlice
