import Ternary.SorrelDistanceLower

/-! Removing the diagonal and comparing the two bounds. -/
namespace Ternary.SorrelDistance
open Cycle Lift
set_option maxHeartbeats 13990000
set_option maxRecDepth 13996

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
open SorrelPanel (letters half halves)
open SorrelCap (energy)
open SorrelRestrict (cost keep avg)
open SorrelStretch (inner col uniform)
variable [DecidableEq ι]

theorem without (I : List α) (w : Code ι α) (d : L.Nodup)
    (p : 0≤a) (r : a≤1) :
    L.length*(L.length*(SorrelRestrict.mean a)^I.length - 1) ≤
      SorrelShape.mass I w L a := by
  have h := lower I w L p r
  rw [SorrelCap.split I w d] at h
  grind

theorem both (h : Sep I w L) (d : L.Nodup) (p : half≤a) (r : a≤1) :
    (L.length : Rat)^2*(SorrelRestrict.mean a)^I.length ≤
      L.length*(2*(a+half)^I.length) :=
  Rat.le_trans (lower I w L (Rat.le_trans SorrelPanel.positive p) r) (SorrelCap.upper h d p)

end Ternary.SorrelDistance
