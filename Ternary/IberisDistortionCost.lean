import Ternary.IberisDistortionRadius

/-! The simultaneous displacement discrepancy has a quadratic tail. -/
namespace Ternary.IberisDistortion
open Cycle Lift
set_option maxHeartbeats 18810000
set_option maxRecDepth 18816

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
theorem cost (A : List (Box n)) (L : Nat) :
    L^2*volume (fun x => ¬Close L A x)≤n*(A.length*2^n) := by
  have y : total A singles≤n*A.length := by
    apply GentianLedger.total_limit
    intro B _
    have := all_sides B
    omega
  have j := Nat.le_trans (variance_tail A L) (Nat.mul_le_mul_right _ y)
  rw [Nat.mul_assoc] at j
  apply Nat.le_trans _ j
  apply Nat.mul_le_mul_left
  apply GentianCouple.monotone
  intro x p e
  exact p (radius e)

end Ternary.IberisDistortion
