import Ternary.JasmineScaleLocalized

/-! A fixed surcharge for each list entry. -/
namespace Ternary.JasmineShift
open Cycle Lift
set_option maxHeartbeats 18990000
set_option maxRecDepth 18996

open Lower Chart
open GentianChannels (span)
open GentianLedger
variable {α : Type} {L : List α} {n a t D c q : Nat} {B C : Box n}
variable {v : Bool} {U A : List (Box n)} {x : Window n}
theorem add_cost (f g : α → Nat) (e : ∀ b∈L, g b+a≤f b) :
    total L g+a*L.length≤total L f := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [total_cons,total_cons,List.length_cons,Nat.mul_succ]
    have p := ih (fun c w => e c (by simp [w]))
    have z := e b (by simp)
    omega

end Ternary.JasmineShift
