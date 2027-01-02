import Ternary.IberisFinalCons

/-! The final eligible degree is the original degree. -/
namespace Ternary.IberisFinal
open Cycle Lift
set_option maxHeartbeats 18570000
set_option maxRecDepth 18576

open Lower Chart
open GentianLedger (whole advance kept)
open HyacinthAtom (debit)
variable {α : Type} {b : α} {U V : List α} {f : α → Nat}
variable {k H : Nat}
open IberisOrder
open IberisWeave
theorem complete (h : ∀ b∈U, f b≤k) : (sweep f U k).length=U.length := by
  induction U with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sweep,List.length_append,ih (by simp)]
      rfl
  | cons b U ih =>
    rw [cons,ite_eq_left (h b (by simp)),ih (fun c p => h c (by simp [p])),List.length_cons]

end Ternary.IberisFinal
