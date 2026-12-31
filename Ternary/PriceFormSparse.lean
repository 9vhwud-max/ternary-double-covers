import Ternary.PriceFormEdits

/-! Each endpoint table is affine on its selected rare coordinates. -/
namespace Ternary.PriceForm
open Cycle Lift
set_option maxHeartbeats 8590000
set_option maxRecDepth 8596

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
theorem affine {W : Atlas d} {g : Tables d} {E : Bits d} {e : Colors d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (r : Sparse W E e) (b : Bool) (s : Six) :
    Flat (special e (W s)) (fixedAt g E b s) := by
  intro i j a m p y
  cases k : E i
  · exact internal g (.inl k) a s b y
  cases l : E j
  · exact internal g (.inr l) a s b y
  have q : W s i=e i := of_decide_eq_true m
  have w : W s j=e j := of_decide_eq_true p
  have z : bend (g s) i j (endAt E b y)=0 :=
    Classical.byContradiction fun t =>
      PriceOrder.no_link (t:=s) f h n
        ⟨a,BalanceMixed.alone (r i k) q,BalanceMixed.alone (r j l) w,_,t⟩
  simpa only [bend,slope,fixedAt,active k,active l] using z

end Ternary.PriceForm
