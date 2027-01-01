import Ternary.SorrelMatchVariance

/-! A pair-energy floor for every list. -/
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
theorem lower (I : List α) (w : Code ι α) (L : List ι)
    (p : 0≤a) (r : a≤1) :
    (L.length : Rat)^2*(SorrelRestrict.mean a)^I.length ≤ energy I w L a := by
  have h := SorrelMatch.positive I L (fun x => SorrelMatch.residual I (w x)) p r
  simp only [SorrelMatch.exactGap,SorrelSum.minus,SorrelSum.constant] at h
  rw [show (L.length : Rat)^2*(SorrelRestrict.mean a)^I.length =
      L.length*(L.length*(SorrelRestrict.mean a)^I.length) by grind]
  exact (Rat.le_iff_sub_nonneg _ _).mpr h

end Ternary.SorrelDistance
