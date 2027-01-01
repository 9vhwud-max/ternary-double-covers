import Ternary.SorrelEchoGram

/-! Only a pair and its reversal can contribute. -/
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
theorem each (I : List α) (w : Code ι α) {f : ι → Rat} (p : ∀ x∈L, Bound (f x) 1)
    (t : e∈pairs L) (s : q∈pairs L) :
    edge f e*edge f q*dot I w e q≤4^I.length := by
  have u := ((SorrelWalsh.edgeUnit p t).mul (SorrelWalsh.edgeUnit p s)).2
  rw [Rat.mul_one] at u
  rw [SorrelPhase.inner]
  have nn : (0:Rat)≤4^I.length := Rat.pow_nonneg (by decide)
  split
  · simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right u nn
  rw [Rat.mul_zero]
  exact nn

theorem column (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) (t : e∈pairs L) :
    tot (pairs L) (fun q => edge f e*edge f q*dot I w e q) ≤ 2*4^I.length := by
  apply SorrelRows.charge d t
  · exact fun q s => each I w p t s
  intro q s v
  apply SorrelPairs.unique h t s
  apply Classical.byContradiction
  intro a
  apply v
  rw [SorrelPhase.inner,ite_eq_right a,Rat.mul_zero]

end Ternary.SorrelEcho
