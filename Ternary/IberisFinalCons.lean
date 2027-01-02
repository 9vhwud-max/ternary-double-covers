import Ternary.IberisWeaveSublist

/-! One extra occurrence increments its own layer exactly once. -/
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
theorem extra (f : α → Nat) (k : Nat) (b : α) (U : List α) :
    (slab f k (b::U)).length=(slab f k U).length+(if f b=k then 1 else 0) := by
  by_cases p : f b=k <;> simp [slab,p]

theorem cons (f : α → Nat) (k : Nat) (b : α) (U : List α) :
    (sweep f (b::U) k).length=(sweep f U k).length+(if f b≤k then 1 else 0) := by
  induction k with
  | zero => simpa only [sweep,Nat.le_zero] using extra f 0 b U
  | succ k ih =>
    rw [sweep,sweep,List.length_append,List.length_append,ih,extra]
    split <;> split <;> split <;> omega

end Ternary.IberisFinal
