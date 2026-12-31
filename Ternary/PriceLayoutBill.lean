import Ternary.PriceLayoutComplement

/-! The two endpoint bills sum to twice the original bill. -/
namespace Ternary.PriceLayout
open Cycle Lift
set_option maxHeartbeats 8580000
set_option maxRecDepth 8586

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
theorem reflect {W : Atlas d} {g : Tables d} {E : Bits d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d) (v : Outside W E) :
    2*bill g=bill (fixedAt g E false)+bill (fixedAt g E true) := by
  have p (y : Bits d) : total g y+total g (shift (outsideMask E) y)=
      total (fixedAt g E false) y+total (fixedAt g E true) y := by
    have m := mirror _ _ (flat f h n v) y
    rw [←show upper (outsideMask E) y=
      shift (outsideMask E) (erase (outsideMask E) y) from rfl,off,onFace] at m
    exact m
  have t := congrArg (area (n:=d)) (funext p)
  rw [Marshjay.add,Marshjay.add,translate,TagMass.mass,TagMass.mass,TagMass.mass] at t
  omega

end Ternary.PriceLayout
