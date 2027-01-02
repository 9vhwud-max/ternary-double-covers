import Ternary.HyacinthSamplingSwap

/-! A pointwise payment by all active members below the cap. -/
namespace Ternary.HyacinthSelective
open Cycle Lift
set_option maxHeartbeats 18430000
set_option maxRecDepth 18436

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
theorem floor_sum {U : List α} {f : α → Nat} (h : ∀ C∈U, a≤l*f C) :
    a*U.length≤l*total U f := by
  induction U with
  | nil => simp
  | cons b U ih =>
    rw [List.length_cons,total_cons,Nat.mul_succ,Nat.add_comm,Nat.mul_add]
    exact Nat.add_le_add (h _ (by simp)) (ih (fun C p => h C (by simp [p])))

theorem floor_cap {U : List α} {f : α → Nat} (H : Nat)
    (h : ∀ C∈U, a≤l*f C) :
    a*debit H U.length≤l*GentianLedger.whole H U f := by
  unfold debit GentianLedger.whole
  split
  · exact floor_sum h
  · simp

end Ternary.HyacinthSelective
