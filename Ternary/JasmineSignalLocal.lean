import Ternary.JasmineSignalEdge

/-! The exceptional entries cost only a full quota. -/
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
theorem at_list (H : Nat) (e : ∀ C∈U, Edge v D c q B C) :
    advance H U (span (!v) B)+(D+c)*kept H U ≤
      whole H U (span v B)+q*c*H*more H U.length := by
  by_cases h : U.length≤H
  · rw [whole,ite_eq_left h,more,ite_eq_right (by omega),Nat.mul_zero,Nat.add_zero,
      advance,kept,List.take_of_length_le h]
    exact add_cost _ _ (fun C w => (e C w).1)
  · rw [more,ite_eq_left (by omega),Nat.mul_one]
    exact Nat.le_trans (cap_cost H _ (fun C w => (e C w).2)) (Nat.le_add_left _ _)

end Ternary.JasmineSignal
