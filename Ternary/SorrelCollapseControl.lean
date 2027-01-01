import Ternary.SorrelCollapseSizes

/-! Summed quadratic energy of the off-diagonal. -/
namespace Ternary.SorrelCollapse
open Cycle Lift
set_option maxHeartbeats 13860000
set_option maxRecDepth 13866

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
open SorrelGradient (phase row sign2 sign3)
open SorrelPhase (atom dot)
variable [DecidableEq ι]
open SorrelWalsh (W off edge)
theorem bound (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) :
    tot (words alphabet I.length) (fun v => off I L w f v^2)
      ≤ (L.length : Rat)^2*(2*4^I.length) := by
  rw [SorrelEcho.energy]
  have z : (0:Rat)≤2*4^I.length :=
    Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by decide))
  exact Rat.le_trans (SorrelSum.cap fun _ g => SorrelEcho.column h d p g)
    (Rat.mul_le_mul_of_nonneg_right (cap d) z)

end Ternary.SorrelCollapse
