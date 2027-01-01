import Ternary.SorrelExtendCheap

/-! A simultaneous conclusion for exponentially many tests. -/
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
theorem many (h : Double A) (L : List ι)
    (x : ι → Face n) (j : ι → Nat) (g : ι → Point n → Point n)
    (s : ∀ i∈L, Preserves (g i)) (u : L.length≤2^r)
    (w : ∀ i∈L, j i+r+2≤stages (count (x i))) :
    ∃ y, ∀ i∈L, Safe A (x i) (j i) (g i y) := by
  apply SorrelSparse.simultaneous h L x j g s
  have t : tot L (fun i => toll (x i) (j i))*2^r ≤L.length*SorrelPanel.half := by
    rw [←SorrelSum.right]
    exact SorrelSum.cap (fun i l => cheap (x i) (w i l))
  have a := Rat.natCast_le_natCast.mpr u
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at a
  have b := Rat.mul_le_mul_of_nonneg_right a SorrelPanel.positive
  have q := Rat.mul_lt_mul_of_pos_right
    (show SorrelPanel.half<leak by decide +kernel) (Rat.pow_pos (n:=r) (by decide : (0:Rat)<2))
  apply (Rat.mul_lt_mul_right (Rat.pow_pos (n:=r) (by decide : (0:Rat)<2))).mp
  grind

end Ternary.SorrelExtend
