import Ternary.SorrelHolderErase

/-! Cost of both deleted occurrences. -/
namespace Ternary.SorrelWeight
open Cycle Lift
set_option maxHeartbeats 14060000
set_option maxRecDepth 14066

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
def correction (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat)
    (g : ι×ι → Rat) :=
  tot (pairs L) (fun e => dist I w half e*(g e*(f e.1+f e.2)))

theorem refund (I : List α) (w : Code ι α) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) {g : ι×ι → Rat} (u : ∀ e∈pairs L, Bound (g e) 1) :
    Bound (correction I L w f g) (mass I w L half*2) := by
  unfold correction mass
  rw [←SorrelSum.right]
  apply SorrelSum.signed
  intro e t
  obtain ⟨a,b,_⟩ := good t
  have h := (u e t).mul ((p _ a).add (p _ b))
  rw [Rat.one_mul,show (1:Rat)+1=2 by decide +kernel] at h
  exact (Bound.nonneg (SorrelSeries.nonneg I (w e.1) (w e.2) SorrelPanel.positive)).mul h

end Ternary.SorrelWeight
