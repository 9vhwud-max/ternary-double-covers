import Ternary.PriceBalanceExclusive

/-! Realize a trigger on any common avoiding complement. -/
namespace Ternary.PriceBound
open Cycle Lift
set_option maxHeartbeats 8700000
set_option maxRecDepth 8706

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
  {s : Six} {y : Bits d} {i : Fin d}

theorem reads {r : Colors d} (a : ∀ k, r k≠W s k) :
    observe (W s) (mix E (sample e y) r)=endAt E false (low e (W s) y) := by
  funext k
  cases h : E k <;> simp [observe,endAt,low,mix,h,a]

theorem away_at (p : Trigger W g E e s y i) : sample e y i≠W s i := by
  have m : W s i=e i := of_decide_eq_true p.2.1
  rw [m]
  exact away _ _

theorem drop {r : Colors d} (u : Sparse W E e) (p : Trigger W g E e s y i)
    (a : ∀ k, r k≠W s k) : Drop W g (mix E (sample e y) r) s i := by
  have m : W s i=e i := of_decide_eq_true p.2.1
  constructor
  · intro v n t
    exact n (u i p.1 v s (t.trans m) m)
  have q := p.2.2
  simp only [fixedAt,PriceForm.active p.1] at q
  have l : endAt E false (low e (W s) y) i=false := by
    simp [endAt,mix,p.1,PriceSample.marked y i p.2.1]
  unfold side
  rw [reads a]
  have z : put (endAt E false (low e (W s) y)) i false=endAt E false (low e (W s) y) := by
    simpa only [l] using same (endAt E false (low e (W s) y)) i
  rwa [z]

end Ternary.PriceBound
