import Ternary.IberisCountPayment

/-! A simultaneous second-moment bound with the actual singleton count. -/
namespace Ternary.IberisCount
open Cycle Lift
set_option maxHeartbeats 18800000
set_option maxRecDepth 18806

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
theorem variance_tail (A : List (Box n)) (L : Nat) :
    L^2*volume (fun x => ¬Typical L A x)≤total A singles*2^n := by
  have z := census_mono 1 1 (payment A L)
  rw [census_mul,exact_energy] at z
  exact z

end Ternary.IberisCount
