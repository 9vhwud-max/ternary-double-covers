import Ternary.SorrelWalshDecompose

/-! Exchanging the column and edge sums. -/
namespace Ternary.SorrelEcho
open Cycle Lift
set_option maxHeartbeats 13850000
set_option maxRecDepth 13856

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
theorem gram (V : List β) (A : List γ) (u : γ → Rat) (B : γ → β → Rat) :
    tot V (fun v => (tot A (fun e => u e*B e v))^2) =
      tot A (fun e => tot A (fun q => u e*u q*tot V (fun v => B e v*B q v))) := by
  have p : ∀ s : Rat, s^2=s*s := by intro s; grind
  simp only [p,SorrelExchange.times]
  rw [swap]
  apply SorrelSum.same
  intro e _
  rw [swap]
  apply SorrelSum.same
  intro q _
  rw [← SorrelSum.scale]
  apply SorrelSum.same
  intro v _
  grind

theorem energy (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat) :
    tot (words alphabet I.length) (fun v => off I L w f v^2) =
      tot (pairs L) (fun e => tot (pairs L) (fun q =>
        edge f e*edge f q*dot I w e q)) :=
  gram (words alphabet I.length) (pairs L) (edge f) (atom I w)

end Ternary.SorrelEcho
