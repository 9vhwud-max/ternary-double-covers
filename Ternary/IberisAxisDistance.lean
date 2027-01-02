import Ternary.IberisCompareCombined

/-! Count both directions of a change of pair support. -/
namespace Ternary.IberisAxis
open Cycle Lift
set_option maxHeartbeats 18830000
set_option maxRecDepth 18836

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
def shift (B C : Box n) := loss B C+loss C B

def Match (h R : Nat) (B C : Box n) :=
  contrary B C<h*(2*shift B C+R) ∧ shift B C<4*h*(contrary B C+R)

theorem flip (h R : Nat) (B C : Box n) : Match h R B C ↔ Match h R C B := by
  rw [Match,Match,shift,shift,(reverse B C).2,Nat.add_comm (loss B C)]

end Ternary.IberisAxis
