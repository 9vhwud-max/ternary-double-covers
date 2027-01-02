import Ternary.PrimulaColourRow

/-! Read the side relation on the actual table. -/
namespace Ternary.PrimulaColour
open Cycle Lift
set_option maxHeartbeats 23580000
set_option maxRecDepth 23586

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
theorem read (B : α → Box d) (z : α) (h : row R (B z)) :
    ∀ c∈table B, R (c 0 z) (c 1 z) := by
  induction d with
  | zero =>
    intro c v
    contradiction
  | succ d ih =>
    rw [row] at h
    intro c v
    rw [table] at v
    rcases List.mem_cons.mp v with rfl | t
    · exact h.1
    exact ih (fun y => (B y).2) h.2 _ t

end Ternary.PrimulaColour
