import Ternary.SorrelFrameTransfer

/-! Full signed transfer including arbitrary bounded tests. -/
namespace Ternary.SorrelFrame
open Cycle Lift
set_option maxHeartbeats 14260000
set_option maxRecDepth 14266

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable [DecidableEq ι] {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelTravel (Pay tri)
open SorrelTruncate (avoid allow)
open SorrelTests (Cost test)

open SorrelLift (twist side localQ mult unitPrice)
open SorrelContrast (same xi live pay plusFee minusFee)
open SorrelWitness (edgeSign free)
variable {F : Pay ι} {r : Rat}
open SorrelCube (block)
open SorrelAnchor (applyAxis)
open SorrelRim (whole both)
open SorrelThin (flux)
theorem triple (hb : 1≤b) (hp : 0≤p) (k : b*p≤1) (h : Sep I w L) (d : L.Nodup) :
    Bound (tri L (whole I w b (1+2*p))) (9*flux b p^I.length) :=
  SorrelTests.raw (transfer hb hp k h d)

theorem mixed (hb : 1≤b) (hp : 0≤p) (k : b*p≤1)
    (h : Sep I w L) (d : L.Nodup) {f : ι → Rat} {g : ι×ι → Rat}
    (j : ∀ x, Bound (f x) 1) (t : ∀ e, Bound (g e) 1) :
    Bound (test L (whole I w b (1+2*p)) f g) (9*flux b p^I.length) :=
  transfer hb hp k h d f g j t

end Ternary.SorrelFrame
