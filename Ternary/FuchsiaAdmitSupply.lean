import Ternary.FuchsiaAdmitPay

/-! One global bound for all partners of a fixed reference. -/
namespace Ternary.FuchsiaAdmit
open Cycle Lift
set_option maxHeartbeats 17580000
set_option maxRecDepth 17586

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
open FuchsiaRows
theorem budget (h : Double A) (B : Box n) :
    leak*tot A (load (plan B))≤2 := by
  have p := SorrelConstant.tensor h (valid B)
  rw [ratePlan,Rat.mul_one] at p
  exact p

end Ternary.FuchsiaAdmit
