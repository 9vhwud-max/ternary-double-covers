import Ternary.IberisFinalLength

/-! A block at a constant price has known total and prefix cost. -/
namespace Ternary.IberisPrefix
open Cycle Lift
set_option maxHeartbeats 18580000
set_option maxRecDepth 18586

open Lower Chart
open GentianLedger (whole advance kept)
open HyacinthAtom (debit)
variable {α : Type} {b : α} {U V : List α} {f : α → Nat}
variable {k H : Nat}
open IberisOrder
open IberisWeave
open IberisFinal
theorem flat (h : ∀ b∈V, f b=k) : total V f=k*V.length := by
  induction V with
  | nil => simp
  | cons b V ih =>
    rw [total_cons,h b (by simp),ih (fun c u => h c (by simp [u])),List.length_cons,
        Nat.mul_succ,Nat.add_comm]

theorem flat_take (h : ∀ b∈V, f b=k) (H : Nat) : advance H V f=k*kept H V :=
  flat (fun c p => h c (List.mem_of_mem_take p))

end Ternary.IberisPrefix
