import Ternary.PriceEdgeBound

/-! The average number of profitable slots is at most three halves. -/
namespace Ternary.PriceEven
open Cycle Lift
set_option maxHeartbeats 8740000
set_option maxRecDepth 8746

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

theorem pay (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (v : Outside W E) (r : Sparse W E e) :
    2*bill (token W g E e)≤3*2^d := by
  have k (z : Bits d) :
      total (token W g E e) z+2*total (leaf (token W g E e)) z≤3 := by
    apply PriceEdge.bound
    have b := (PriceEdge.bounds f h n r z).1
    have c := PriceEdge.endpoint f h n v e z
    omega
  have y0 := Marshjay.mono _ _ k
  rw [Marshjay.add,Marshjay.mul,TagMass.mass,TagMass.mass,Marshjay.const] at y0
  have y1 := PriceProof.twice f h n r
  omega

end Ternary.PriceEven
