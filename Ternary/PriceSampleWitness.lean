import Ternary.PriceSampleMonotone

/-! A strict drop under reflection needs a decreasing single bit. -/
namespace Ternary.PriceSample
open Cycle Lift
set_option maxHeartbeats 8610000
set_option maxRecDepth 8616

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
theorem marked {e w : Colors d} (y : Bits d) (i : Fin d)
    (k : special e w i=true) : low e w y i=false := by
  simp [low,Reedjay.read_sample,erase,k]

theorem witness {e w : Colors d} {f : Bits d → Nat}
    (p : Flat (special e w) f) (y : Bits d) (h : f (high e w y)<f (low e w y)) :
    ∃ i, special e w i=true ∧ f (put (low e w y) i true)<f (low e w y) := by
  apply Classical.byContradiction
  intro z
  apply Nat.not_le_of_gt h
  exact rising p (marked y) fun i u => Nat.le_of_not_gt fun q => z ⟨i,u,q⟩

end Ternary.PriceSample
