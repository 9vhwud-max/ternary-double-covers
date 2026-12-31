import Ternary.PriceProofCharge

/-! Net losses are at most the number of profitable slots. -/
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

theorem comparison (f : Full W) (h : Exact W g) (n : bill g≤2^d) (r : Sparse W E e)
    (s : Six) (y : Bits d) :
    token W g E e s y≤lowerBill W (fixedAt g E false) e s y ∧
    lowerBill W (fixedAt g E false) e s y≤upperBill W (fixedAt g E false) e s y+
      token W g E e s y := by
  by_cases a : Earn W g E e s y
  · rw [PriceProof.yes a,PriceShift.unit f h n r a]
    exact ⟨Nat.le_refl _,Nat.le_add_left _ _⟩
  rw [PriceProof.no a,Nat.add_zero]
  exact ⟨Nat.zero_le _,Nat.le_of_not_gt a⟩

theorem bounds (f : Full W) (h : Exact W g) (n : bill g≤2^d) (r : Sparse W E e)
    (y : Bits d) :
    total (token W g E e) y≤total (lowerBill W (fixedAt g E false) e) y ∧
    total (lowerBill W (fixedAt g E false) e) y≤total (upperBill W (fixedAt g E false) e) y+
      total (token W g E e) y := by
  unfold total
  rw [←sum_add]
  exact ⟨sum_le _ _ fun s => (comparison f h n r s y).1,
    sum_le _ _ fun s => (comparison f h n r s y).2⟩

end Ternary.PriceEdge
