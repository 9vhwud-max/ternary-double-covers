import Ternary.SorrelUpperSum

/-! Nonnegative weights on frozen and free coordinates. -/
namespace Ternary.SorrelBand
open Cycle Lift
set_option maxHeartbeats 14800000
set_option maxRecDepth 14806

variable {α ι : Type} {n m j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelStep (leak reserve)
open SorrelTail (price)
open SorrelError (Face count good fits put omitAt)
variable {A : List (Box n)}

abbrev Symbol := Option Letter
abbrev Fee := Symbol → Rat
abbrev Plan := Word Fee
def apply4 (p f : Fee) :=
  p none*f none+p (some 0)*f (some 0)+
  p (some 1)*f (some 1)+p (some 2)*f (some 2)

theorem add (p f g : Fee) :
    apply4 p (fun x => f x+g x)=apply4 p f+apply4 p g := by
  unfold apply4
  grind

theorem scale (p f : Fee) (z : Rat) :
    apply4 p (fun x => z*f x)=z*apply4 p f := by
  unfold apply4
  grind

theorem mono {p f g : Fee} (h : ∀ x, 0≤p x) (k : ∀ x, f x≤g x) :
    apply4 p f≤apply4 p g := by
  have s (x : Symbol) := Rat.mul_le_mul_of_nonneg_left (k x) (h x)
  exact addLe (addLe (addLe (s _) (s _)) (s _)) (s _)

end Ternary.SorrelBand
