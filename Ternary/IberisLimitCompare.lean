import Ternary.IberisMeasureScale

/-! Add a common scale to both nonnegative statistics. -/
namespace Ternary.IberisLimit
open Cycle Lift
set_option maxHeartbeats 18850000
set_option maxRecDepth 18856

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
def Comparable (h R : Nat) (B C : Box n) :=
  contrary B C+R≤2*h*(shift B C+R) ∧
  shift B C+R≤(4*h+1)*(contrary B C+R)

theorem compare (p : 0<h) (e : Match h R B C) : Comparable h R B C := by
  obtain ⟨i,j⟩ := e
  have r := Nat.le_mul_of_pos_left R p
  unfold Comparable
  grind

end Ternary.IberisLimit
