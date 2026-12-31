import Ternary.PriceBoundCrowded

/-! Each profitable slot earns exactly one. -/
namespace Ternary.PriceShift
open Cycle Lift
set_option maxHeartbeats 8710000
set_option maxRecDepth 8716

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

theorem unit (f : Full W) (h : Exact W g) (n : bill g≤2^d) (u : Sparse W E e)
    (a : Earn W g E e s y) : lowerBill W (fixedAt g E false) e s y=1 := by
  obtain ⟨i,p⟩ := PriceBlock.find f h n u a
  obtain ⟨r,l⟩ := TagSplit.avoid (W s) (W s)
  have b (k) := (l k).1
  have m : mix E (sample e y) r i≠W s i := by
    simpa only [mix,p.1,ite_true] using PriceBound.away_at p
  have z := PriceEnd.owner h (PriceBound.drop u p b) m
  rw [live,PriceBound.reads b] at z
  exact z

end Ternary.PriceShift
