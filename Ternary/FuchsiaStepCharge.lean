import Ternary.FuchsiaStepGain

/-! A separate charge for a conflicting singleton letter. -/
namespace Ternary.FuchsiaStep
open Cycle Lift
set_option maxHeartbeats 17550000
set_option maxRecDepth 17556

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
theorem conflict : 1≤delta*z^(70*K) := by
  have p := Rat.mul_le_mul_of_nonneg_left (scale 70) (show 0≤delta by decide +kernel)
  rw [Nat.mul_comm K] at p
  exact Rat.le_trans (by decide +kernel) p

end Ternary.FuchsiaStep
