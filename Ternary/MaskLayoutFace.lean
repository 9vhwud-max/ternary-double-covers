import Ternary.MaskLayoutCommon

/-! Every meeting is one full Boolean face, with no missing vertices. -/
namespace Ternary.MaskLayout
open Cycle Lift
set_option maxHeartbeats 9150000
set_option maxRecDepth 9156

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
open MaskProbe (debt fee invoice burden)
open MaskRule (tip row)
open TagLift (bonus)
open MaskEdge (Low credit quiet lowCount blank cost)
open MaskCriterion (Single)
open MaskBridge (SameOutside)
theorem outside {e : Colors d} {i : Fin d} {b c : Box d} {y z : Bits d}
    (a : 0<bill e i b c y) (p : 0<bill e i b c z) : SameOutside (common e b c) y z := by
  obtain ⟨u,v⟩ := factors a
  obtain ⟨k,l⟩ := factors p
  intro j q
  cases r : mask e b j
  · exact MaskRule.exterior (MaskBridge.pair u).2.1 (MaskBridge.pair k).2.1 r
  have t : mask e c j=false := by simpa [common,r] using q
  exact MaskEcho.exterior v l t

theorem face {e : Colors d} {i : Fin d} {b c : Box d} {y : Bits d}
    (a : 0<bill e i b c y) : bill e i b c=MaskLift.cell (common e b c) y := by
  classical
  funext z
  by_cases h : SameOutside (common e b c) y z
  · rw [inside a h,MaskLift.inside (fun j q => (h j q).symm)]
  have t : bill e i b c z=0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_not_gt fun p => h (outside a p))
  rw [t]
  have r : ∃ j, common e b c j=false ∧ y j≠z j := by
    apply Classical.byContradiction
    intro u
    exact h (fun j m => Classical.byContradiction fun v => u ⟨j,m,v⟩)
  obtain ⟨j,m,g⟩ := r
  symm
  unfold MaskLift.cell
  apply MaskSpot.missing j
  simp [m,Ne.symm g]

end Ternary.MaskLayout
