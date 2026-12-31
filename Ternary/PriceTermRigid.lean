import Ternary.PriceTermLine

/-! One decreasing singleton slot forces the three unit off groups. -/
namespace Ternary.PriceTerm
open Cycle Lift
set_option maxHeartbeats 8640000
set_option maxRecDepth 8646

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
theorem budget (a b : Hue → Nat) (k : Nat) (r : Hue)
    (p : ∀ x, 2+a x=k+b x) (q : a 0+a 1+a 2=k) (t : b r<a r) :
    ∀ x, a x=1 ∧ b x=0 := by
  have := p r
  have := p 0
  have := p 1
  have := p 2
  intro x
  rcases Woodjay.letters x with rfl|rfl|rfl <;> omega

def Drop (W : Atlas d) (g : Tables d) (x : Colors d) (s : Six) (i : Fin d) :=
  Solo W s i ∧ side W g x i true s<side W g x i false s

theorem rigid {W : Atlas d} {g : Tables d} {x : Colors d} {s : Six} {i : Fin d}
    (h : Exact W g) (p : Drop W g x s i) (a : Hue) :
    group W g x i false a=1 ∧ group W g x i true a=0 := by
  apply budget _ _ (sum6 (side W g x i false)) (W s i) (tally h x i)
  · exact PriceOrigin.partition _ _
  unfold group
  rw [PriceOrigin.one _ _ p.1,PriceOrigin.one _ _ p.1]
  exact p.2

end Ternary.PriceTerm
