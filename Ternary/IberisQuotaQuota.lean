import Ternary.IberisQuotaDrop

/-! Compare the whole and prefix savings after one cutoff increase. -/
namespace Ternary.IberisQuota
open Cycle Lift
set_option maxHeartbeats 18590000
set_option maxRecDepth 18596

open Lower Chart
open GentianLedger (whole advance kept)
open HyacinthAtom (debit)
variable {α : Type} {b : α} {U V : List α} {f : α → Nat}
variable {k H : Nat}
open IberisOrder
open IberisWeave
open IberisFinal
open IberisPrefix
theorem quota (H k : Nat) (f : α → Nat) (U : List α) :
    let L := sweep f U k
    let L' := sweep f U (k+1)
    (k+1)*debit H L'.length+whole H L f ≤ (k+1)*debit H L.length+whole H L' f ∧
    (k+1)*kept H L'+advance H L f=(k+1)*kept H L+advance H L' f := by
  have z : ∀ b∈slab f (k+1) U, f b=k+1 := fun _ h => (layer.mp h).2
  exact ⟨drop H _ (fun _ h => Nat.le_succ_of_le (swept.mp h).2) z,append H _ z⟩

end Ternary.IberisQuota
