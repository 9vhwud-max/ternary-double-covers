import Ternary.JasmineNextCount

/-! The actual mass of marks strictly above a threshold. -/
namespace Ternary.JasmineRaise
open Cycle Lift
set_option maxHeartbeats 19130000
set_option maxRecDepth 19136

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
open JasmineNext
def tailMass (A : List (Box n)) (H : Nat) :=
  census 1 1 (fun x => bill H (GentianSelect.number A x))

theorem zero_cap (p : ∀ x, GentianSelect.number A x≤H+1) :
    tailMass A H=0 := by
  have e : (fun x => bill H (GentianSelect.number A x))=(fun _ => (0:Nat)) := by
    funext x
    have := p x
    unfold bill; split <;> omega
  unfold tailMass
  rw [e]
  have z := census_mul (d:=n) 1 1 0 (fun _ => 1)
  simpa only [Nat.zero_mul] using z

end Ternary.JasmineRaise
