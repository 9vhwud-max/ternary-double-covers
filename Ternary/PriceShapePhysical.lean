import Ternary.PriceShapeSelect

/-! The endpoint law applies at each physical assignment of the unbalanced axes. -/
namespace Ternary.PriceShape
open Cycle Lift
set_option maxHeartbeats 8570000
set_option maxRecDepth 8576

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
theorem linear {W : Atlas d} {g : Tables d} {E : Bits d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d) (v : Outside W E) (x : Colors d) :
    Linear (total (faces W g E x)) := by
  intro p q e y
  cases u : E p
  · cases w : E q
    · have m : Local W p q := ⟨v p u,v q w⟩
      exact BalancePolar.quiet (BalanceDefect.exact_faces h E x) m
        (BalanceDefect.silent_faces x u w (PriceOrder.silent f h n e m)) y
    exact BalanceSlice.frozen x (.inr w) e y
  exact BalanceSlice.frozen x (.inl u) e y

theorem price {W : Atlas d} {g : Tables d} {E : Bits d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d) (v : Outside W E) (x : Colors d) :
    2*sum6 (fun s => fixedAt g E false s (observe (W s) x))+
      sum6 (fun s => fixedAt g E true s (observe (W s) x))=6 :=
  PriceFix.formula (BalanceDefect.exact_faces h E x) (linear f h n v x)

end Ternary.PriceShape
