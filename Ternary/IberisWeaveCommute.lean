import Ternary.IberisOrderMembership

/-! An arbitrary Boolean eligibility filter commutes with each layer. -/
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
theorem commute (p : α → Bool) (f : α → Nat) (k : Nat) (U : List α) :
    (slab f k U).filter p=slab f k (U.filter p) := by
  rw [slab,slab,List.filter_filter,List.filter_filter]
  apply congrArg (fun g => U.filter g)
  funext b
  exact Bool.and_comm _ _

end Ternary.IberisWeave
