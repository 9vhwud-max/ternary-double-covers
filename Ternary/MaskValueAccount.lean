import Ternary.MaskValueUnit

/-! The global criterion pays a fixed allowance per actual occurrence. -/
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
noncomputable def gain (L : List (Box d)) (e : Colors d) :=
  2*blank L e+gather L (profit L e)

noncomputable def risk (L : List (Box d)) (e : Colors d) := gather L (excess L e)

theorem account {L : List (Box d)} (h : Double L) (e : Colors d) :
    4*2^d+gain L e≤4*L.length+risk L e := by
  have u := MaskEdge.global h e
  have v := MaskValue.sum L L e
  unfold gain risk
  unfold cost at u
  omega

theorem cover {L : List (Box d)} (h : Double L) {e : Colors d}
    (u : risk L e≤gain L e) : 2^d≤L.length := by
  have v := account h e
  omega

theorem strict {L : List (Box d)} (h : Double L) {e : Colors d}
    (u : risk L e<gain L e) : 2^d<L.length := by
  have v := account h e
  omega

theorem balanced {L : List (Box d)} (h : Double L) {e : Colors d}
    (u : ∀ c∈L, ∀ i, Single e c i → burden L e c≤4) : 2^d≤L.length := by
  apply cover h (e:=e)
  by_cases t : 0<risk L e
  · obtain ⟨c,n,v⟩ := MaskGrid.pick (show 0<gather L (excess L e) from t)
    unfold excess at v
    obtain ⟨_,i,k⟩ := MaskCriterion.positive (show 0<burden L e c by omega)
    have j := u c n i k
    omega
  omega

end Ternary.MaskValue
