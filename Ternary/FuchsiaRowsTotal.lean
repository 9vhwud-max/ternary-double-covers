import Ternary.FuchsiaRowsSchedule

/-! Every local fee has rate one. -/
namespace Ternary.FuchsiaRows
open Cycle Lift
set_option maxHeartbeats 17570000
set_option maxRecDepth 17576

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
theorem localRate (s : Side) : rate (row s) shrink=1 := by
  cases s with
  | one x => revert x; decide +kernel
  | omitOne x => revert x; decide +kernel

theorem ratePlan (B : Box n) : product (plan B) shrink=1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [plan,SorrelScale.product,localRate,ih,Rat.one_mul]

end Ternary.FuchsiaRows
