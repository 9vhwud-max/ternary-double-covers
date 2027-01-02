import Ternary.JasmineProductRead

/-! Charge one marked ordered edge without a symmetry assumption. -/
namespace Ternary.JasmineBudget
open Cycle Lift
set_option maxHeartbeats 19110000
set_option maxRecDepth 19116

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
theorem incident (g : Box n → Box n → Bool) (A : List (Box n)) (x : Window n) :
    flag (Event g A x)≤site g A x (min 1) := by
  unfold flag
  split
  next e =>
    obtain ⟨B,u,C,w,b,c,d⟩ := e
    have t : 0<deg g (units A x) B :=
      incidence.mpr ⟨C,List.mem_filter.mpr ⟨w,decide_eq_true c⟩,d⟩
    have z : B∈units A x := List.mem_filter.mpr ⟨u,decide_eq_true b⟩
    exact Nat.le_trans (show 1≤min 1 (deg g (units A x) B) by omega)
      (part (fun B => min 1 (deg g (units A x) B)) z)
  · exact Nat.zero_le _

end Ternary.JasmineBudget
