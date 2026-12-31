import Ternary.PriceEdgeComparison

/-! The low endpoint bounds the number of slots that can earn. -/
namespace Ternary.PriceEdge
open Cycle Lift
set_option maxHeartbeats 8730000
set_option maxRecDepth 8736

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
open PriceProof (token leaf)
variable {W : Atlas d} {g : Tables d} {E : Bits d} {e : Colors d}
  {s : Six} {y : Bits d}

theorem endpoint (f : Full W) (h : Exact W g) (n : bill g≤2^d) (v : Outside W E)
    (e : Colors d) (y : Bits d) :
    2*total (lowerBill W (fixedAt g E false) e) y+
      total (lowerBill W (fixedAt g E true) e) y=6 :=
  PriceShape.price f h n v (sample e y)

theorem bound (A : Tables d) (y : Bits d) (c : total A y≤3) :
    total A y+2*total (leaf A) y≤3 := by
  by_cases a : total A y=1
  · have k : total (leaf A) y=total A y := by
      unfold total
      simp only [leaf,ite_eq_left a]
    omega
  have k : total (leaf A) y=0 := by
    unfold total
    simp only [leaf,ite_eq_right a,sum6,Nat.add_zero]
  omega

end Ternary.PriceEdge
