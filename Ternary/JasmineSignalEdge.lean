import Ternary.JasmineShiftCapped

/-! A directed row uses its actual reverse cost. -/
namespace Ternary.JasmineSignal
open Cycle Lift
set_option maxHeartbeats 19000000
set_option maxRecDepth 19006

open Lower Chart
open GentianChannels (span)
open GentianLedger
variable {α : Type} {L : List α} {n a t D c q : Nat} {B C : Box n}
variable {v : Bool} {U A : List (Box n)} {x : Window n}
open JasmineShift
def Edge (v : Bool) (D c q : Nat) (B C : Box n) : Prop :=
  span (!v) B C+(D+c)≤span v B C ∧ span (!v) B C+(D+c)≤q*c

instance (v : Bool) (D c q : Nat) (B C : Box n) : Decidable (Edge v D c q B C) := by
  unfold Edge; infer_instance

def more (H d : Nat) := if H<d then 1 else 0

theorem tick (H : Nat) (L : List α) : kept (H+1) L=kept H L+more H L.length := by
  simp only [kept_eq,more]
  split <;> omega

end Ternary.JasmineSignal
