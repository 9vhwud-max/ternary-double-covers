import Ternary.SorrelFourthMoment

/-! The fourth moment at the other pair words. -/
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
theorem samples (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) :
    tot (pairs L) (fun e => W I L w f (word I w e)^4)
      ≤ 12*(L.length : Rat)^2*4^I.length := by
  have y := SorrelDoubleton.integral h d (fun v => W I L w f v^4)
    (by
      intro v
      rw [show W I L w f v^4=(W I L w f v^2)^2 by grind]
      exact square _)
  apply Rat.le_trans y
  have r := Rat.mul_le_mul_of_nonneg_left (global h d p) (by decide : (0:Rat)≤2)
  grind

end Ternary.SorrelFourth
