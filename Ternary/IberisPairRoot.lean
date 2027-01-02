import Ternary.IberisPairSimultaneous

/-! Choose a square-root scale common to all boxes. -/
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
theorem root (A : List (Box n)) (p : 0<n) :
    ∃ R : Nat, 0<R ∧ n≤R^2 ∧ R^2≤4*n ∧
      ∀ h : Nat, h*volume (fun x => ¬Uniform (2*h+1) R A x)≤A.length*2^n := by
  obtain ⟨R,r,d,t⟩ := GentianFlex.root p
  exact ⟨R,r,d,t,fun h => simultaneous A h r d⟩

end Ternary.IberisPair
