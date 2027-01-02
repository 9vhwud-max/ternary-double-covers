import Ternary.HyacinthCharterBudget

/-! Combine anchored budgets without estimating the number of marked boxes. -/
namespace Ternary.HyacinthPrice
open Cycle Lift
set_option maxHeartbeats 18450000
set_option maxRecDepth 18456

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
open HyacinthReceipt
open HyacinthSampling
open GentianChannels (span)
open GentianZone (within)
open GentianVariance (singles)
open HyacinthSelective
open HyacinthCharter
theorem combine {U : List α} {f z : α → Nat}
    (s : ∀ b∈U, Y*f b≤H*z b) : Y*total U f≤H*total U z := by
  induction U with
  | nil => simp
  | cons b U ih =>
    rw [total_cons,total_cons,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (s b (by simp)) (ih (fun C h => s C (by simp [h])))

theorem collect {z : Box n → Nat} (p : Budget g A Y z) (h : H≤A.length) :
    Y*sample g A (debit H)≤H*total A z := by
  rw [swap]
  exact combine (fun B u => p B u _ h)

end Ternary.HyacinthPrice
