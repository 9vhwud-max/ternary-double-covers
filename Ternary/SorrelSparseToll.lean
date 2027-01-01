import Ternary.SorrelCoreSafe

/-! Paying each face only its normalized charge. -/
namespace Ternary.SorrelSparse
open Cycle Lift
set_option maxHeartbeats 14990000
set_option maxRecDepth 14996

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
def toll (x : Face n) (j : Nat) : Rat :=
  2*2^j*((2:Rat)^stages (count x))⁻¹

theorem average (h : Double A) (x : Face n) (j : Nat) :
    leak*avg (bad A x j)≤toll x j := by
  have t := SorrelExtreme.normalized h x j
  have u : (0:Rat)<2^stages (count x) := Rat.pow_pos (by decide)
  apply Rat.le_of_mul_le_mul_right _ u
  unfold toll
  rw [Rat.mul_assoc (2*2^j),Rat.mul_comm ((2:Rat)^stages (count x))⁻¹ ((2:Rat)^stages (count x)),
    cancelInv u,Rat.mul_one]
  grind

end Ternary.SorrelSparse
