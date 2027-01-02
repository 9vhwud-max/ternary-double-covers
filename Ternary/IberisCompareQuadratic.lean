import Ternary.IberisDistortionCost

/-! A ratio-scale allowance for the difference of ranks. -/
namespace Ternary.IberisCompare
open Cycle Lift
set_option maxHeartbeats 18820000
set_option maxRecDepth 18826

open Lower Chart FuchsiaRule FuchsiaSpread
open GentianHead (degree)
open GentianEdge (sid)
open GentianEnergy (gap energy)
open GentianVariance (singles all_sides variance)
open GentianVolume (volume vol_add)
open FuchsiaSelect (flag)
variable {n h R L : Nat} {B C : Box n} {A : List (Box n)} {x : Window n}
open IberisStars
open IberisDrift
open IberisEnergy
open IberisCount
open IberisDistortion
open IberisGuard
theorem quadratic (A : List (Box n)) (h : Nat) (r : 0<R) (d : n≤R^2) :
    h^2*volume (fun x => ¬Close (h*R) A x)≤A.length*2^n := by
  have y := cost A (h*R)
  rw [Nat.mul_pow] at y
  have z := Nat.mul_le_mul_right (A.length*2^n) d
  apply Nat.le_of_mul_le_mul_left _ (show 0<R^2 from Nat.pow_pos r)
  grind

end Ternary.IberisCompare
