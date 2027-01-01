import Ternary.FuchsiaSpreadDirection

/-! Adding the positive scores. -/
namespace Ternary.FuchsiaGain
open Cycle Lift
set_option maxHeartbeats 17640000
set_option maxRecDepth 17646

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
open FuchsiaLetters
open FuchsiaSpread
def earn (v : Bool) (B C : Box n) :=
  6*pairs B+2*P*distance B C+5*Q*opt v (loss C B)
def spend (v : Bool) (B C : Box n) :=
  n+P*pairs B+3*P*loss B C+70*K*opt v (contrary B C)

theorem firstCount (B : Box (n+1)) : pairs B=isPair B.1+pairs B.2 := by
  cases h : B.1 <;> simp [pairs,h,isPair,Nat.add_comm]

theorem optAdd (v : Bool) (a b : Nat) : opt v (a+b)=opt v a+opt v b := by
  cases v <;> rfl

theorem collect (v : Bool) (B C : Box (n+1)) :
    earn v B C=credit v B.1 C.1+earn v B.2 C.2 := by
  simp only [earn,credit,firstCount,distance,loss,events,optAdd,Nat.mul_add]
  ac_rfl

end Ternary.FuchsiaGain
