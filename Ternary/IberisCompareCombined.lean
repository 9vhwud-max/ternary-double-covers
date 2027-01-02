import Ternary.IberisCompareQuadratic

/-! A joint window event with no restriction on the displacement scale. -/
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
def Ready (h R : Nat) (A : List (Box n)) (x : Window n) :=
  Guard h R A x ∧ Close (h*R) A x

theorem combined (A : List (Box n)) (p : 0<h) (r : 0<R) (d : n≤R^2) :
    h^2*volume (fun x => ¬Ready h R A x)≤(2*h+1)*(A.length*2^n) := by
  have u := vol_add (D:=fun x => ¬Ready h R A x) (E:=fun x => ¬Guard h R A x)
    (F:=fun x => ¬Close (h*R) A x) (fun x b => by
      by_cases i : Guard h R A x
      · exact Or.inr fun w => b ⟨i,w⟩
      · exact Or.inl i)
  have a := Nat.mul_le_mul_left (h^2) u
  have b := Nat.mul_le_mul_left h (together A p r d)
  have c := quadratic A h r d
  grind

end Ternary.IberisCompare
