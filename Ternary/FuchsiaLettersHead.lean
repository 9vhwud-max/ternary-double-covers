import Ternary.FuchsiaLettersSpace

/-! Directional prices on the six sides. -/
namespace Ternary.FuchsiaLetters
open Cycle Lift
set_option maxHeartbeats 17610000
set_option maxRecDepth 17616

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
open FuchsiaProduct
def inLetter : Side → Side → Nat
  | .omitOne _,.one _ => 1
  | _,_ => 0

def clash : Side → Side → Nat
  | .one x,.one y => if x=y then 0 else 1
  | _,_ => 0

def opt (v : Bool) (i : Nat) := if v then i else 0

def credit (v : Bool) (s e : Side) :=
  6*isPair s + (2*P)*diff s e + 5*Q*opt v (inLetter e s)
def debit (v : Bool) (s e : Side) :=
  1+P*isPair s+3*P*inLetter s e+70*K*opt v (clash s e)

theorem symmetric (s e : Side) :
    diff s e=diff e s ∧ clash s e=clash e s := by
  cases s <;> cases e <;> simp [diff,clash,eq_comm]

end Ternary.FuchsiaLetters
