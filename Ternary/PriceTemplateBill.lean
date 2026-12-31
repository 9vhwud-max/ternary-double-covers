import Ternary.PriceTemplateOpposite

/-! Four simultaneous charges reconstruct four times the bill. -/
namespace Ternary.PriceTemplate
open Cycle Lift
set_option maxHeartbeats 8600000
set_option maxRecDepth 8606

open Rustywing (Hue)
open Marshjay
open Larkjay
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Fernjay (Flat slope bend erase mirror)
open Bronzejay (Six Atlas Twice)
open TagProjection
open TagMass (total)
open TagAngle (Linear)
open BalanceCost (upper)
variable {d : Nat}
open BalanceWeight (mix faces Outside)
open BalanceMixed (Sparse)
open TagSix (Rare)
open BalanceExterior (Local)
open PriceShape (endAt fixedAt)
def lowerBill (W : Atlas d) (g : Tables d) (e : Colors d) : Tables d :=
  fun s x => g s (low e (W s) x)

def upperBill (W : Atlas d) (g : Tables d) (e : Colors d) : Tables d :=
  fun s x => g s (high e (W s) x)

theorem both {W : Atlas d} {g : Tables d} {e : Colors d}
    (p : ∀ s, Flat (special e (W s)) (g s)) :
    bill (lowerBill W g e)+bill (upperBill W g e)=2*bill g := by
  rw [bill,bill,bill,←sum_add,←sum_mul]
  apply congrArg sum6
  funext s
  exact one e (W s) _ (p s)

theorem four {W : Atlas d} {g : Tables d} {E : Bits d} {e : Colors d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d) (v : Outside W E)
    (r : Sparse W E e) :
    bill (lowerBill W (fixedAt g E false) e)+bill (upperBill W (fixedAt g E false) e)+
    (bill (lowerBill W (fixedAt g E true) e)+bill (upperBill W (fixedAt g E true) e))=4*bill g := by
  rw [both (PriceForm.affine f h n r false),both (PriceForm.affine f h n r true)]
  have a := PriceLayout.reflect f h n v
  omega

end Ternary.PriceTemplate
