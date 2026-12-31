import Ternary.PriceShiftUnit

/-! One of the two translated vertices has no other profitable slot. -/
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

def Alone (W : Atlas d) (g : Tables d) (E : Bits d) (e : Colors d)
    (s : Six) (y : Bits d) := ∀ t, Earn W g E e t y → s=t

theorem isolate (f : Full W) (h : Exact W g) (n : bill g≤2^d) (u : Sparse W E e)
    (a : Earn W g E e s y) :
    Alone W g E e s y ∨ Alone W g E e s (twiceRead e (W s) y) := by
  obtain ⟨i,p⟩ := PriceBlock.find f h n u a
  by_cases l : Alone W g E e s y
  · exact .inl l
  right
  intro t b
  apply Classical.byContradiction
  intro k
  obtain ⟨j,q⟩ := PriceBlock.find f h n u b
  have r := PriceBound.pair h u (PriceBlock.stays p) q k
  apply l
  intro v c
  apply Classical.byContradiction
  intro w
  obtain ⟨z,m⟩ := PriceBlock.find f h n u c
  have g0 := PriceBound.pair h u p m w
  have D := PriceBalance.exclusive r g0 (PriceBound.away_at (PriceBlock.stays p))
    (PriceBound.away_at p)
  exact PriceBlock.changed _ _ _ p.2.1 D

end Ternary.PriceShift
