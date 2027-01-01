import Ternary.FuchsiaPriceGap

/-! A normalized fee on trits and on free coordinates. -/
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
def row : Side → Fee
  | .one x => fun t =>
    if t.isNone then 0 else if t=some x then z⁻¹ else delta*z⁻¹/2
  | .omitOne x => fun t =>
    if t.isNone then tilt*norm⁻¹ else if t=some x then 0 else (1-tilt)*norm⁻¹/2

def plan : {n : Nat} → Box n → Plan n
  | 0,_ => ()
  | _+1,B => (row B.1, plan B.2)

theorem nonneg (s : Side) (t : Symbol) : 0≤row s t := by
  cases s <;> simp only [row] <;> split <;> try split
  all_goals decide +kernel

end Ternary.FuchsiaRows
