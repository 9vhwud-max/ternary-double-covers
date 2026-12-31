import Ternary.MaskCriterionPositive

/-! Compute unused credit and the excess edge cost of an occurrence. -/
namespace Ternary.MaskValue
open Cycle Lift
set_option maxHeartbeats 9110000
set_option maxRecDepth 9116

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
noncomputable def profit (L : List (Box d)) (e : Colors d) (c : Box d) :=
  4-(4*credit e c+burden L e c)

noncomputable def excess (L : List (Box d)) (e : Colors d) (c : Box d) :=
  burden L e c-4

theorem unit (L : List (Box d)) (e : Colors d) (c : Box d) :
    4*credit e c+burden L e c+profit L e c=4+excess L e c := by
  classical
  unfold profit excess credit
  split
  · rename_i u
    rw [MaskCriterion.harmless L u]
  all_goals omega

theorem sum (K L : List (Box d)) (e : Colors d) :
    4*lowCount K e+gather K (burden L e)+gather K (profit L e)=
      4*K.length+gather K (excess L e) := by
  induction K with
  | nil => rfl
  | cons b K ih =>
    have t := unit L e b
    change 4*(credit e b+lowCount K e)+(burden L e b+gather K (burden L e))+
      (profit L e b+gather K (profit L e))=
      4*(K.length+1)+(excess L e b+gather K (excess L e))
    omega

end Ternary.MaskValue
