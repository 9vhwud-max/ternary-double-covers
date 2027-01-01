import Ternary.FuchsiaBasisFund

/-! Moving in units of the long scale. -/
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
theorem doubling : 2≤z^K :=
  Rat.le_trans (by decide +kernel) (SorrelBounds.lower one K)

theorem scale (j : Nat) : (2:Rat)^j≤z^(K*j) := by
  rw [pMul]
  exact powerLe (by decide) doubling j

theorem boost : z^(5*Q)≤2 := by
  have t : z^(5*Q)≤((8:Rat)/7)^5 :=
    SorrelBounds.block (r:=Q) one (by decide +kernel) (by decide +kernel) (by omega)
  exact Rat.le_trans t (by decide +kernel)

end Ternary.FuchsiaStep
