import Ternary.FuchsiaGainTwo

/-! Adding the negative scores. -/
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
theorem bill (v : Bool) (B C : Box (n+1)) :
    spend v B C=debit v B.1 C.1+spend v B.2 C.2 := by
  simp only [spend,debit,firstCount,contrary,loss,events,optAdd,Nat.mul_add]
  ac_rfl

end Ternary.FuchsiaGain
