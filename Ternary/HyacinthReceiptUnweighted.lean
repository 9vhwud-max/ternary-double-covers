import Ternary.HyacinthReceiptTransform

/-! Extract a form with no loss in the list size. -/
namespace Ternary.HyacinthReceipt
open Cycle Lift
set_option maxHeartbeats 18410000
set_option maxRecDepth 18416

open Lower Chart FuchsiaRule
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
open HyacinthRow HyacinthPopulation
open FuchsiaTransfer (CoMarks)
open FuchsiaSelect (flag)
open GentianVolume (volume)
variable {n q m Y Z H R t a l : Nat} {v : Bool} {α : Type}
variable {g : Box n → Box n → Bool} {B C : Box n} {A : List (Box n)} {x : Window n}
open HyacinthVertex
open HyacinthIncident
theorem unweighted (s : Simple g)
    (c : ∀ i, i≤A.length → Y*sample g A (debit i)≤i*Z) :
    Y*volume (Event g A)≤Z := by
  have h := transform s c
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos A.length)
  have r : A.length*Z≤(A.length+1)*Z :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  grind

end Ternary.HyacinthReceipt
