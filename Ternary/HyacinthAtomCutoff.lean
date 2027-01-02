import Ternary.HyacinthScaleRecover

/-! Degree and reciprocal payments truncated at the same cap. -/
namespace Ternary.HyacinthAtom
open Cycle Lift
set_option maxHeartbeats 18280000
set_option maxRecDepth 18286

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
def debit (H d : Nat) := if d≤H then d else 0

def credit (q H d : Nat) := if 0<d ∧ d≤H then ticket q d else 0

theorem base (q d : Nat) : debit 0 d=0 ∧ credit q 0 d=0 := by
  by_cases h : d=0 <;> simp [debit,credit,h]

end Ternary.HyacinthAtom
