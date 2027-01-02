import Ternary.IberisAmountLinear

/-! Convert the individual floor into a whole-list inequality. -/
namespace Ternary.IberisAmount
open Cycle Lift
set_option maxHeartbeats 18600000
set_option maxRecDepth 18606

open Lower Chart
open GentianLedger (whole advance kept)
open HyacinthAtom (debit)
variable {α : Type} {b : α} {U V : List α} {f : α → Nat}
variable {k H : Nat}
open IberisOrder
open IberisWeave
open IberisFinal
open IberisPrefix
open IberisQuota
variable {a l S : Nat} {g : α → Nat}
theorem curve (H : Nat) (p : Priced f g a l S U) :
    a*(2*whole H U f+S*debit H U.length)≤l*whole H U g := by
  unfold whole debit
  split
  · exact linear p
  · simp

end Ternary.IberisAmount
