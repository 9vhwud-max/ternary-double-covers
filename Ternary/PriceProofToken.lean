import Ternary.PriceShiftAlone

/-! Unit indicator and isolation count. -/
namespace Ternary.PriceProof
open Cycle Lift
set_option maxHeartbeats 8720000
set_option maxRecDepth 8726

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
open PriceTemplate (low high lowerBill upperBill)
open PriceBlock (Earn Trigger twiceRead)
open TagSymmetry (Solo)
open PriceOrigin (bank)
open PriceTerm (group live side Drop rigid)
def token (W : Atlas d) (g : Tables d) (E : Bits d) (e : Colors d) : Tables d :=
  fun s y => if upperBill W (fixedAt g E false) e s y<lowerBill W (fixedAt g E false) e s y
    then 1 else 0

def leaf (A : Tables d) : Tables d :=
  fun s y => if total A y=1 then A s y else 0

variable {W : Atlas d} {g : Tables d} {E : Bits d} {e : Colors d}
  {s : Six} {y : Bits d}

theorem yes (a : Earn W g E e s y) : token W g E e s y=1 := ite_eq_left a

theorem no (a : ¬Earn W g E e s y) : token W g E e s y=0 := ite_eq_right a

theorem one (a : Earn W g E e s y) (b : PriceShift.Alone W g E e s y) :
    total (token W g E e) y=1 := by
  unfold total
  have r : (fun t => token W g E e t y)=(fun t => if t=s then 1 else 0) := by
    funext t
    by_cases u : t=s
    · subst t; simp only [yes a,ite_true]
    rw [ite_eq_right u,no (fun h => u (b t h).symm)]
  rw [r,one6]

end Ternary.PriceProof
