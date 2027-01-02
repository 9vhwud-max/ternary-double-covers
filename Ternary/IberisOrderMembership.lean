import Ternary.IberisOrderSlices

/-! Each absolute cutoff keeps exactly the entries below its ceiling. -/
namespace Ternary.IberisOrder
open Cycle Lift
set_option maxHeartbeats 18550000
set_option maxRecDepth 18556

open Lower Chart
open GentianLedger (whole advance kept)
open HyacinthAtom (debit)
variable {α : Type} {b : α} {U V : List α} {f : α → Nat}
variable {k H : Nat}
theorem swept : b∈sweep f U k ↔ b∈U ∧ f b≤k := by
  induction k with
  | zero => simp [sweep,layer]
  | succ k ih =>
    rw [sweep,List.mem_append,ih,layer]
    by_cases h : b∈U <;> simp [h] <;> omega

end Ternary.IberisOrder
