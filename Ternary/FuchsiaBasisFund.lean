import Ternary.FuchsiaBasisSet

/-! Power bounds at both ends of the short tilt. -/
namespace Ternary.FuchsiaBasis
open Cycle Lift
set_option maxHeartbeats 17540000
set_option maxRecDepth 17546

open Lower Chart SorrelOrder
open SorrelStep (leak)
open SorrelBand (Fee Plan Symbol Positive)
open SorrelTotal (fee load)
open SorrelScale (product rate cash)
open SorrelConstant (shrink)
open SorrelSum (tot)
variable {m n j l k : Nat} {a b c : Rat}
variable {A : List (Box n)} {B C : Box n} {s e : Side} {v : Bool}
theorem shortLow : 1+step≤z^P :=
  Rat.le_trans (by decide +kernel) (SorrelBounds.lower one P)

theorem shortHigh : z^P≤(1-step)⁻¹ :=
  SorrelBounds.limit one (by decide +kernel) (by decide +kernel)

theorem triple : 1+3*step≤z^(3*P) :=
  Rat.le_trans (by decide +kernel) (SorrelBounds.lower one (3*P))

end Ternary.FuchsiaBasis
