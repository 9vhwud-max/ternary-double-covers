import Ternary.NerinePathsFibre

/-! Characterize the rows in the full answer cell. -/
namespace Ternary.NerinePaths
open Cycle Lift
set_option maxHeartbeats 20920000
set_option maxRecDepth 20926

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
open NerineSplit
theorem belongs (s : Answers α) :
    x ∈ fibre X P s ↔ x ∈ X ∧ ∀ p ∈ P, p x = s p := by
  unfold fibre
  rw [mem]
  simp only [List.forall_mem_map,choose]

end Ternary.NerinePaths
