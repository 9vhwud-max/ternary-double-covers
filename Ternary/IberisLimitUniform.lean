import Ternary.IberisLimitCompare

/-! A single comparison of the two regularized quantities at every occupied window outside the exceptional set. -/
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
def Uniform (h R : Nat) (A : List (Box n)) (x : Window n) :=
  ∀ B∈A, ∀ C∈A, vol x B=1 → vol x C=1 → Comparable h R B C

theorem uniform (p : 0<h) (z : Balanced h R A x) : Uniform h R A x :=
  fun B u C w b c => compare p (z B u C w b c)

end Ternary.IberisLimit
