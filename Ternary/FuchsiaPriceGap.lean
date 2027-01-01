import Ternary.FuchsiaPriceBank

/-! Strict saving for separated omissions and for a change of side size. -/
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
theorem narrow : z^5≤((1-tilt)*norm⁻¹)*(z^P*z^(3*P)) := by
  have h := mulLe shortLow triple (by decide +kernel) (power _)
  exact Rat.le_trans (by decide +kernel)
    (Rat.mul_le_mul_of_nonneg_left h (by decide +kernel : 0≤(1-tilt)*norm⁻¹))

end Ternary.FuchsiaPrice
