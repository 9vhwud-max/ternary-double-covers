import Ternary.SorrelVolumePrice

/-! An exact natural-number tail inequality. -/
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
theorem exactCount (h : Double A) (x : Face n) (j : Nat) :
    21599999999*2^stages (count x)*tail A x j≤43200000000*2^j*3^count x := by
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
  have v := Rat.mul_le_mul_of_nonneg_left (SorrelVolume.priceLow h x j)
    (show (0:Rat)≤21600000000 by decide)
  rw [←Rat.mul_assoc (21600000000:Rat),←Rat.mul_assoc (21600000000:Rat),
      show 21600000000*leak=21599999999 by decide +kernel] at v
  grind

end Ternary.SorrelSlice
