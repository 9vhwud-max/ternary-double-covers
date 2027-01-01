import Ternary.SorrelShapeCosts

/-! The short-range ordered pair bound. -/
namespace Ternary.SorrelShape
open Cycle Lift
set_option maxHeartbeats 13910000
set_option maxRecDepth 13916

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)

variable {f g k : α → β → Rat} {V : List β}
open SorrelCollision (meeting)
open SorrelChamber (stub weight ticket)
variable [DecidableEq ι]
def mass (I : List α) (w : Code ι α) (L : List ι) (a : Rat) :=
  tot (pairs L) (fun e => kernel I (w e.1) (w e.2) a)

theorem short (h : Sep I w L) (d : L.Nodup) (p : 0≤a) (r : 2*a≤1) :
    mass I w L a≤2*(1+a)^I.length := by
  unfold mass
  simp only [←count I a w,←cost I a]
  rw [swap,←SorrelSum.scale]
  exact SorrelSum.mono fun v m => SorrelCensus.bill h d p r (SorrelCollision.size m)

end Ternary.SorrelShape
