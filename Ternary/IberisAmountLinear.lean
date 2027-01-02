import Ternary.IberisQuotaQuota

/-! The price of a reverse loss may be included in the forward floor. -/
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
def Priced (f g : α → Nat) (a l S : Nat) (U : List α) :=
  ∀ c∈U, a*(2*f c+S)≤l*g c

theorem linear (p : Priced f g a l S U) :
    a*(2*total U f+S*U.length)≤l*total U g := by
  induction U with
  | nil => simp
  | cons b U ih =>
    rw [total_cons,total_cons,List.length_cons]
    have u := ih (fun c h => p c (by simp [h]))
    have w := p b (by simp)
    grind

end Ternary.IberisAmount
