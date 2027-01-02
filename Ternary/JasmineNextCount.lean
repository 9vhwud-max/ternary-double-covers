import Ternary.JasmineNextStrict

/-! The fee above the cap only uses nontrivial mark multiplicities. -/
namespace Ternary.JasmineNext
open Cycle Lift
set_option maxHeartbeats 19120000
set_option maxRecDepth 19126

open Lower Chart
open JasmineSignal JasmineScale JasminePrice
open GentianLedger (kept_eq)
open GentianVariance (singles)
open HyacinthVertex HyacinthSampling
variable {n r l j D c q H t : Nat} {B C : Box n} {A L : List (Box n)}
variable {g : Box n → Box n → Bool} {x : Window n}
open JasmineQuota
open JasmineCollect
open JasmineDrift JasmineTotal
open JasmineGrowth
open FuchsiaSelect (flag)
open FuchsiaLocal (part)
open GentianVolume (volume)
open HyacinthIncident (Event)
open HyacinthRow
open JasmineProduct
open JasmineBudget
theorem count {α : Type} (g : α → α → Bool) (p : ∀ b, g b b=false)
    (H : Nat) (L : List α) :
    total L (fun b => more H (deg g L b))≤bill H L.length := by
  by_cases h : H+1<L.length
  · rw [bill,ite_eq_left h,←Nat.one_mul L.length]
    apply GentianLedger.total_limit
    intro b _
    unfold more; split <;> decide
  · have a := GentianLedger.total_limit (t:=0) L
      (fun b => more H (deg g L b)) (by
        intro b w
        have := strict g p L b w
        unfold more; split <;> omega)
    rw [Nat.zero_mul] at a
    exact Nat.le_trans a (Nat.zero_le _)

end Ternary.JasmineNext
