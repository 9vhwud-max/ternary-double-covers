import Ternary.IberisCountVariance

/-! Couple every pair on the same good window. -/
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
def Close (L : Nat) (A : List (Box n)) (x : Window n) :=
  ∀ B∈A, ∀ C∈A, vol x B=1 → vol x C=1 →
    pairs C≤pairs B+2*L ∧ loss C B≤loss B C+2*L

theorem radius (z : Typical L A x) : Close L A x :=
  fun B u C w b c => two b c (z B u b) (z C w c)

end Ternary.IberisDistortion
