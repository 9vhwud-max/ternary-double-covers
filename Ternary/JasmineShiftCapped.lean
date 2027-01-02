import Ternary.JasmineShiftAdditive

/-! A head count with the same surcharge. -/
namespace Ternary.JasmineShift
open Cycle Lift
set_option maxHeartbeats 18990000
set_option maxRecDepth 18996

open Lower Chart
open GentianChannels (span)
open GentianLedger
variable {α : Type} {L : List α} {n a t D c q : Nat} {B C : Box n}
variable {v : Bool} {U A : List (Box n)} {x : Window n}
theorem cap_cost (H : Nat) (g : α → Nat) (e : ∀ b∈L, g b+a≤t) :
    advance H L g+a*kept H L≤t*H := by
  have p := add_cost (L:=L.take H) (fun _ => t) g
    (fun b w => e b (List.mem_of_mem_take w))
  have z := total_limit (t:=t) (L.take H) (fun _ => t) (fun _ _ => Nat.le_refl _)
  exact Nat.le_trans p (Nat.le_trans z (Nat.mul_le_mul_left t (room_left H L)))

end Ternary.JasmineShift
