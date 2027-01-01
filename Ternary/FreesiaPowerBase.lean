import Ternary.FreesiaPowerRecursion

/-! The empty tuple accounts for the base case. -/
namespace Ternary.FreesiaPower
open Cycle Lift
set_option maxHeartbeats 17310000
set_option maxRecDepth 17316

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaScale FreesiaDraw FreesiaPaint FreesiaTable FreesiaVector FreesiaMatched FreesiaCount
open FreesiaRank
open FreesiaTail
open FreesiaMix
open FreesiaQuotient
theorem empty_row (X : List α) (β : Type) : Estimate X 0 β := by
  intro P C f _
  simp [amount,cubes,sample_empty,rank,FreesiaRank.factor,aligned_nil]

theorem every_row (X : List α) (hX : 0<X.length) (k : Nat) (β : Type) :
    Estimate X k β := by
  induction k generalizing β with
  | zero => exact empty_row X β
  | succ k ih => exact raise_row hX (ih (List β))

end Ternary.FreesiaPower
