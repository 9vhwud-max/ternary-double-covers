import Ternary.PriceEvenPay

/-! The four prices contradict a bill at most the Boolean volume. -/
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

theorem cost (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (v : Outside W E) (r : Sparse W E e) :
    6*2^d≤4*bill g+bill (token W g E e) := by
  have k (z : Bits d) : 6≤
      total (lowerBill W (fixedAt g E false) e) z+
      total (upperBill W (fixedAt g E false) e) z+
      (total (lowerBill W (fixedAt g E true) e) z+
      total (upperBill W (fixedAt g E true) e) z)+total (token W g E e) z := by
    have b := (PriceEdge.bounds f h n r z).2
    have c := PriceEdge.endpoint f h n v e z
    omega
  have y0 := Marshjay.mono _ _ k
  simp only [Marshjay.add,TagMass.mass,Marshjay.const,PriceTemplate.four f h n v r] at y0
  rwa [Nat.mul_comm 6]

theorem impossible (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (v : Outside W E) (r : Sparse W E e) : False := by
  have k := pay f h n v r
  have l := cost f h n v r
  have a : 0<2^d := Nat.pow_pos (by decide)
  omega

end Ternary.PriceEven
