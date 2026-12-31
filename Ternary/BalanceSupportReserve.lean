import Ternary.BalanceSupportMark

/-! The complementary bill is a threefold surplus certificate. -/
namespace Ternary.BalanceSupport
open Cycle Lift
set_option maxHeartbeats 8180000
set_option maxRecDepth 8186

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (mix Outside faces)
open BalanceFloor (chosen)
open BalanceCharge (projected)
open BalanceCost (sectionMask upper)
def reserve (W : Atlas d) (g : Tables d) (E : Bits d) (e r : Colors d) : Tables d :=
  fun s x => g s (upper (Mark E e r (W s)) x)

theorem equality {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (m : Valid E e r) (p : Affine W g E e r) :
    bill (projected W g E e)+bill (projected W g E r)+bill (reserve W g E e r)=
      3*bill g := by
  unfold bill
  rw [←sum_add,←sum_add,←sum_mul]
  apply congrArg sum6
  funext s
  exact BalanceCost.bill_eq (separate m (W s)) (g s) (p s)

theorem inequality {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (c : Exact W g) (v : Outside W E) (m : Valid E e r) (p : Affine W g E e r) :
    3*2^d+bill (reserve W g E e r)≤3*bill g := by
  have a := equality m p
  have b := BalanceCharge.both c v e r
  omega

end Ternary.BalanceSupport
