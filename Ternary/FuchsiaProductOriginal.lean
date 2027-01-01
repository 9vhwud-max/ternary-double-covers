import Ternary.FuchsiaRuleMark

/-! Physical points as windows without a star. -/
namespace Ternary.FuchsiaProduct
open Cycle Lift
set_option maxHeartbeats 17600000
set_option maxRecDepth 17606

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
open FuchsiaRule
def embed : {n : Nat} → Point n → Window n
  | 0,_ => ()
  | _+1,x => (some x.1,embed x.2)

theorem trit (x : Fin 3) (s : Side) : see false (some x) s=s.hit x := by
  cases s with
  | one y => revert x y; decide
  | omitOne y => revert x y; decide

theorem physical (x : Point n) (B : Box n) :
    seen false (embed x) B=hit B x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [embed,seen,trit,ih,hit]

end Ternary.FuchsiaProduct
