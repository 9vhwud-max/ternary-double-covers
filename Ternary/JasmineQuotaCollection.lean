import Ternary.JasmineQuotaRow

/-! Compare the true sample with the sliced accounts. -/
namespace Ternary.JasmineQuota
open Cycle Lift
set_option maxHeartbeats 19060000
set_option maxRecDepth 19066

open Lower Chart
open JasmineSignal JasmineScale JasminePrice
open GentianLedger (kept_eq)
open GentianVariance (singles)
open HyacinthVertex HyacinthSampling
variable {n r l j D c q H t : Nat} {B C : Box n} {A L : List (Box n)}
variable {g : Box n → Box n → Bool} {x : Window n}
theorem represented (g : Box n → Box n → Bool) (A : List (Box n)) (H : Nat) :
    K g A H=total A (fun B => cap H B (A.filter (g B))) ∧
    V g A H=total A (fun B => over H B (A.filter (g B))) := by
  unfold K V
  simp only [swap,cap,over,kept_eq]
  exact ⟨rfl,rfl⟩

end Ternary.JasmineQuota
