import Ternary.PrimulaListsSync

/-! The walk letters separate the two ordinary values. -/
namespace Ternary.PrimulaLists
open Cycle Lift
set_option maxHeartbeats 23600000
set_option maxRecDepth 23606

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
open PrimulaSide
theorem bits (b : Bool) :
    accepts (stay b) 0≠accepts (stay b) 1 ∧
    accepts (turn b) 0≠accepts (turn b) 1 := by
  cases b <;> decide

theorem walls :
    accepts (.one 2) 0=accepts (.one 2) 1 ∧
    accepts (.omitOne 2) 0=accepts (.omitOne 2) 1 := ⟨rfl,rfl⟩

end Ternary.PrimulaLists
