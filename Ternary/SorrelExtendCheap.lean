import Ternary.SorrelSparseSimultaneous

/-! Making the charge exponentially small. -/
namespace Ternary.SorrelExtend
open Cycle Lift
set_option maxHeartbeats 15000000
set_option maxRecDepth 15006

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
theorem cheap (x : Face n) (u : j+r+2≤stages (count x)) :
    toll x j*2^r≤SorrelPanel.half := by
  have p : (0:Rat)<2^stages (count x) := Rat.pow_pos (by decide)
  have v := pMono (a:=(2:Rat)) (by decide) u
  rw [pAdd,pAdd] at v
  apply Rat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  rw [show (2:Rat)*SorrelPanel.half=1 by decide +kernel]
  unfold toll
  have t := Rat.mul_le_mul_of_nonneg_right v (Rat.le_of_lt (Rat.inv_pos.mpr p))
  rw [cancelInv p] at t
  grind

end Ternary.SorrelExtend
