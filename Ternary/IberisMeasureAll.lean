import Ternary.IberisAxisUnordered

/-! One inverse-tail estimate for every ordered pair in an arbitrary list. -/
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
def Balanced (h R : Nat) (A : List (Box n)) (x : Window n) :=
  ∀ B∈A, ∀ C∈A, vol x B=1 → vol x C=1 → Match h R B C

theorem all (A : List (Box n)) (p : 0<h) (r : 0<R) (d : n≤R^2) :
    h^2*volume (fun x => ¬Balanced h R A x)≤(2*h+1)*(A.length*2^n) := by
  apply Nat.le_trans _ (combined A p r d)
  apply Nat.mul_le_mul_left
  apply GentianCouple.monotone
  intro x f u
  exact f (fun _ b _ c w i => unordered u b c w i)

end Ternary.IberisMeasure
