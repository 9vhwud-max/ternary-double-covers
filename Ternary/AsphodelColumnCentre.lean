import Ternary.AsphodelOffsetSecond

/-! The prescribed owner is unchanged. -/
namespace Ternary.AsphodelColumn
open Cycle Lift
set_option maxHeartbeats 15640000
set_option maxRecDepth 15646

open Lower Chart Plover
open AsphodelSquare
set_option synthInstance.maxSize 4096
open AsphodelOffset
def centre_checks (u v : Fin 3) : Prop :=

    units (block u v) (corner 0 0 0 0)=[omit4 1 1 1 1,omit4 1 1 2 2] ∧
    units (block u v) (corner 0 0 2 0)=[omit4 1 1 1 1,omit4 2 2 0 1] ∧
    units (block u v) (corner 0 0 0 2)=[omit4 1 1 1 1,omit4 2 2 2 0]

theorem owner : centre_checks 2 1 ∧ centre_checks 1 2 := by
  unfold centre_checks
  exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

end Ternary.AsphodelColumn
