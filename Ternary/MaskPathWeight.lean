import Ternary.MaskChargeMeet

/-! Compute the charges directly from the product sides. -/
namespace Ternary.MaskPath
open Cycle Lift
set_option maxHeartbeats 9180000
set_option maxRecDepth 9186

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
open MaskLayout (bill common Meet)
open MaskQuiet (mass)
open MaskCharge (Touch)
noncomputable def pairCost (e : Colors d) (i : Fin d) (c b : Box d) : Nat := by
  classical
  exact if Touch e i b c then 2^TagCrowd.number (common e b c) else 0

theorem weight (e : Colors d) (i : Fin d) (c b : Box d) :
    mass e i c b=pairCost e i c b := by
  classical
  have u : Meet e i b c ↔ Touch e i b c := ⟨MaskCharge.touch,MaskCharge.meet⟩
  simp only [mass,pairCost,u,TagCrowd.binary]

theorem count (L : List (Box d)) {e : Colors d} {i : Fin d} {c : Box d}
    (a : Single e c i) : burden L e c=gather L (pairCost e i c) := by
  rw [MaskQuiet.formula L a]
  exact congrArg (gather L) (funext (weight e i c))

end Ternary.MaskPath
