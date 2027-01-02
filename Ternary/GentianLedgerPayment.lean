import Ternary.GentianLedgerSizing

/-! Time reversal uses only an ordered prefix. -/
namespace Ternary.GentianLedger
open Cycle Lift
set_option maxHeartbeats 17890000
set_option maxRecDepth 17896

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
theorem total_limit (L : List α) (g : α → Nat) (h : ∀ b∈L, g b≤t) :
    total L g≤t*L.length := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [total_cons,List.length_cons,Nat.mul_succ]
    have p := h b (by simp)
    have q := ih (fun x e => h x (by simp [e]))
    omega

theorem advance_limit (L : List α) (g : α → Nat) (h : ∀ b∈L, g b≤t) :
    advance H L g≤t*H :=
  Nat.le_trans (total_limit _ _ (fun b w => h b (List.mem_of_mem_take w)))
    (Nat.mul_le_mul_left t (room_left _ _))

end Ternary.GentianLedger
