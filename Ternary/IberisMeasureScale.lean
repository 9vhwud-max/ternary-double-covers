import Ternary.IberisMeasureAll

/-! A linear quantile parameter with the total mark mass as budget. -/
namespace Ternary.IberisMeasure
open Cycle Lift
set_option maxHeartbeats 18840000
set_option maxRecDepth 18846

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
open IberisCompare
open IberisAxis
theorem scale (A : List (Box n)) (h : Nat) (r : 0<R) (d : n≤R^2) :
    h*volume (fun x => ¬Balanced (2*h+1) R A x)≤A.length*2^n := by
  have u := all A (show 0<2*h+1 by omega) r d
  have e : h*(2*(2*h+1)+1)≤(2*h+1)^2 := by grind
  have z := Nat.mul_le_mul_right (volume (fun x => ¬Balanced (2*h+1) R A x)) e
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*(2*h+1)+1)
  grind

end Ternary.IberisMeasure
