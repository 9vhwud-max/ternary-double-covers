import Ternary.HyacinthAtomCutoff

/-! The unique moving degree at a cap increment. -/
namespace Ternary.HyacinthAtom
open Cycle Lift
set_option maxHeartbeats 18280000
set_option maxRecDepth 18286

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
theorem stationary (q : Nat) (h : d≠H+1) :
    debit (H+1) d=debit H d ∧ credit q (H+1) d=credit q H d := by
  simp only [debit,credit,show (d≤H+1)=(d≤H) by exact propext (by omega),and_self]

theorem jump (q H : Nat) :
    debit (H+1) (H+1)=H+1 ∧ debit H (H+1)=0 ∧
    credit q (H+1) (H+1)=ticket q (H+1) ∧ credit q H (H+1)=0 := by
  simp [debit,credit,show ¬H+1≤H by omega]

end Ternary.HyacinthAtom
