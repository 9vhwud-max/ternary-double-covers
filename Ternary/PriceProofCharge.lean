import Ternary.PriceProofToken

/-! Charge each profitable incidence to a translated singleton vertex. -/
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
variable {W : Atlas d} {g : Tables d} {E : Bits d} {e : Colors d}
  {s : Six} {y : Bits d}

theorem charge (f : Full W) (h : Exact W g) (n : bill g≤2^d) (r : Sparse W E e)
    (s : Six) (y : Bits d) :
    token W g E e s y ≤ leaf (token W g E e) s y+
      leaf (token W g E e) s (twiceRead e (W s) y) := by
  by_cases a : Earn W g E e s y
  · rcases PriceShift.isolate f h n r a with b|b
    · have k : leaf (token W g E e) s y=token W g E e s y := ite_eq_left (one a b)
      rw [k]; exact Nat.le_add_right _ _
    have c := PriceBlock.gain a
    have k : leaf (token W g E e) s (twiceRead e (W s) y)=1 :=
      (ite_eq_left (one c b)).trans (yes c)
    rw [k,yes a];exact Nat.le_add_left _ _
  rw [no a];exact Nat.zero_le _

theorem twice (f : Full W) (h : Exact W g) (n : bill g≤2^d) (r : Sparse W E e) :
    bill (token W g E e)≤2*bill (leaf (token W g E e)) := by
  rw [bill,bill,←sum_mul]
  apply sum_le
  intro t
  have z := Marshjay.mono _ _ (charge f h n r t)
  unfold twiceRead at z
  rw [Marshjay.add,translate] at z
  simpa only [Nat.two_mul] using z

end Ternary.PriceProof
