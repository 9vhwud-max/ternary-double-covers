import Ternary.SorrelCollapseControl

/-! A fourth-moment bound without an injectivity hypothesis. -/
namespace Ternary.SorrelFourth
open Cycle Lift
set_option maxHeartbeats 13870000
set_option maxRecDepth 13876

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
theorem localBound (I : List α) (w : Code ι α) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) (v : List Slot) :
    W I L w f v^4 ≤
      2*(L.length : Rat)^2+2*off I L w f v^2 := by
  rw [show W I L w f v^4=(W I L w f v^2)^2 by grind,SorrelWalsh.split I d]
  apply Rat.le_trans (SorrelScalar.squareDiff _ _)
  exact addLe (Rat.mul_le_mul_of_nonneg_left (SorrelWalsh.diagBound p) (by decide)) Rat.le_refl

theorem global (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) :
    tot (words alphabet I.length) (fun v => W I L w f v^4)
      ≤ 6*(L.length : Rat)^2*4^I.length := by
  have t := SorrelSum.mono (L:=words alphabet I.length)
    (fun v _ => localBound I w d p v)
  rw [SorrelSum.plus,SorrelSum.constant,SorrelCollapse.settings,SorrelSum.scale] at t
  apply Rat.le_trans t
  have r := Rat.mul_le_mul_of_nonneg_left (SorrelCollapse.bound h d p)
    (by decide : (0:Rat)≤2)
  grind

end Ternary.SorrelFourth
