import Ternary.MaskEdgeCredit

/-! The reference inequality by physical edge counts. -/
namespace Ternary.MaskEdge
open Cycle Lift
set_option maxHeartbeats 9090000
set_option maxRecDepth 9096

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
noncomputable def lowCount (L : List (Box d)) (e : Colors d) := gather L (credit e)
noncomputable def blank (L : List (Box d)) (e : Colors d) := gather L (quiet e)
noncomputable def cost (L : List (Box d)) (e : Colors d) := gather L (burden L e)

theorem global {L : List (Box d)} (h : Double L) (e : Colors d) :
    4*2^d+2*blank L e≤4*lowCount L e+cost L e := by
  have u := MaskWeight.increase L _ _ (fun _ m => limit h e m)
  rw [MaskWeight.add,MaskWeight.add,MaskWeight.mul,MaskWeight.integrate] at u
  have a : (fun y => gather L (base e y))=fun _ => 2 := funext fun _ => h _
  rw [a,Marshjay.const] at u
  unfold blank lowCount cost
  have v := MaskProbe.exchange h e
  omega

end Ternary.MaskEdge
