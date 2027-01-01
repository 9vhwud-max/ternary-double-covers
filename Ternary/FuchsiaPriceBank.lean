import Ternary.FuchsiaStepCharge

/-! Strict saving when both omissions agree. -/
namespace Ternary.FuchsiaPrice
open Cycle Lift
set_option maxHeartbeats 17560000
set_option maxRecDepth 17566

open Lower Chart SorrelOrder
open SorrelStep (leak)
open SorrelBand (Fee Plan Symbol Positive)
open SorrelTotal (fee load)
open SorrelScale (product rate cash)
open SorrelConstant (shrink)
open SorrelSum (tot)
variable {m n j l k : Nat} {a b c : Rat}
variable {A : List (Box n)} {B C : Box n} {s e : Side} {v : Bool}
open FuchsiaBasis
open FuchsiaStep
theorem same : z^5≤norm⁻¹*z^P := by
  exact Rat.le_trans (by decide +kernel)
    (Rat.mul_le_mul_of_nonneg_left shortLow (by decide +kernel : 0≤norm⁻¹))

theorem apart : z^5*z^P≤(1+tilt)*norm⁻¹ :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left shortHigh (power 5)) (by decide +kernel)

end Ternary.FuchsiaPrice
