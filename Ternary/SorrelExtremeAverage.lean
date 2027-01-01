import Ternary.SorrelExtremeLow

/-! Physical meaning of the tail count. -/
namespace Ternary.SorrelExtreme
open Cycle Lift
set_option maxHeartbeats 14970000
set_option maxRecDepth 14976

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
theorem read (A : List (Box n)) (x : Face n) (j : Nat) :
    3^count x*avg (bad A x j)=(tail A x j:Rat) := by
  unfold bad tail
  rw [SorrelProfile.swap,←SorrelSum.scale,SorrelVolume.cast]
  exact SorrelSum.same (fun b _ => one x j b)

theorem normalized (h : Double A) (x : Face n) (j : Nat) :
    leak*2^stages (count x)*avg (bad A x j)≤2*2^j := by
  have a := SorrelVolume.priceLow h x j
  rw [←read] at a
  apply Rat.le_of_mul_le_mul_right (c:=(3:Rat)^count x) _ (Rat.pow_pos (by decide))
  grind

end Ternary.SorrelExtreme
