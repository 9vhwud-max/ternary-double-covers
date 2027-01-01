import Ternary.SorrelCancelOrientation

/-! Joint imbalance summed over all pairs. -/
namespace Ternary.SorrelCancel
open Cycle Lift
set_option maxHeartbeats 14090000
set_option maxRecDepth 14096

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

open SorrelPanel (half halves)
open SorrelShape (mass)
open SorrelUniform (mag sample)
open SorrelTilt (dist)
open SorrelAxis (base chip rate)
open SorrelTilt (total)
open SorrelHolder (freshSum)
open SorrelWeight (correction)

theorem absolute (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) : cost I L w f≤9*rate^I.length := by
  rw [fold]
  exact (SorrelScatter.cancel h d p (fun _ _ => size _)).2

theorem physical {B : ι → Box m} {P : (α → Letter) → Point m} {R : List (Box m)}
    (c : Double (L.map B++R)) (r : SorrelTriple.Pull I w L B P)
    (d : L.Nodup) {f : ι → Rat} (p : ∀ x∈L, Bound (f x) 1) :
    cost I L w f ≤ 9*rate^I.length :=
  absolute (SorrelTriple.sep c r) d p

end Ternary.SorrelCancel
