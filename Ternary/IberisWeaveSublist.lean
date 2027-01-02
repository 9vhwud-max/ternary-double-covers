import Ternary.IberisWeaveCommute

/-! Eligibility also commutes with the entire price sweep. -/
namespace Ternary.IberisWeave
open Cycle Lift
set_option maxHeartbeats 18560000
set_option maxRecDepth 18566

open Lower Chart
open GentianLedger (whole advance kept)
open HyacinthAtom (debit)
variable {α : Type} {b : α} {U V : List α} {f : α → Nat}
variable {k H : Nat}
open IberisOrder
theorem sublist (p : α → Bool) (f : α → Nat) (U : List α) (k : Nat) :
    (sweep f U k).filter p=sweep f (U.filter p) k := by
  induction k with
  | zero => exact commute p f 0 U
  | succ k ih => rw [sweep,List.filter_append,ih,commute,sweep]

end Ternary.IberisWeave
