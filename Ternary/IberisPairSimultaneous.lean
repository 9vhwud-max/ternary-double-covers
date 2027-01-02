import Ternary.IberisLimitUniform

/-! A two-sided comparison at every support distance. -/
namespace Ternary.IberisPair
open Cycle Lift
set_option maxHeartbeats 18860000
set_option maxRecDepth 18866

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
open IberisMeasure
open IberisLimit
theorem simultaneous (A : List (Box n)) (h : Nat) (r : 0<R) (d : n≤R^2) :
    h*volume (fun x => ¬Uniform (2*h+1) R A x)≤A.length*2^n := by
  apply Nat.le_trans _ (scale A h r d)
  apply Nat.mul_le_mul_left
  apply GentianCouple.monotone
  intro x f u
  exact f (uniform (by omega) u)

end Ternary.IberisPair
