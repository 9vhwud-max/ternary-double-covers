import Ternary.SorrelDecayTrap

/-! Necessary two-evaluation condition on its pair mass. -/
namespace Ternary.SorrelDecay
open Cycle Lift
set_option maxHeartbeats 14500000
set_option maxRecDepth 14506

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelRange (pass)
open SorrelColumn
open SorrelSum (tot)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelPrice (moment)
open SorrelTransfer (probe Band)
open SorrelSigned (cap capPos capLe)
variable {k : Rat} {U V : Bitset → Rat} {R : Nat}
open SorrelOrigin (weight)
variable {Y X : Rat}
open SorrelSupply (bulk tar bud)
open SorrelSeries (Code)
open SorrelTags (Sep)
open SorrelOutput (P D)
open SorrelSquare (gap)
variable [DecidableEq ι] {w : Code ι α} {I : List α} {L : List ι}
open SorrelMetrics (Fit)
open SorrelReduction (bill)
theorem necessity (h : Sep I w L) (d : L.Nodup) (p : 1≤k)
    (t : 8≤k^I.length) (s : 1≤m) (e : b=k^m)
    (q : ∀ j, 96*m≤j → j≤2*(96*m) → Fit b (k^j)) :
    half*SorrelShape.mass I w L (b*half)^2 ≤
      L.length*(bill I.length m (D I w L b) b (b^384)+9^(96*m)*bud I.length b) := by
  have r := Rat.mul_le_mul_of_nonneg_left (SorrelOutput.constant I w L b)
    (show 0≤half by decide +kernel)
  rw [←Rat.mul_assoc half,Rat.mul_comm half (L.length : Rat), Rat.mul_assoc] at r
  apply Rat.le_trans r
  apply Rat.mul_le_mul_of_nonneg_left (separated h d p t s e q)
  exact Rat.natCast_nonneg

end Ternary.SorrelDecay
