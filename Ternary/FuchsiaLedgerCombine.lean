import Ternary.FuchsiaCountPick

/-! The total price for one arbitrary reference. -/
namespace Ternary.FuchsiaLedger
open Cycle Lift
set_option maxHeartbeats 17710000
set_option maxRecDepth 17716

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
open FuchsiaGain
open FuchsiaRecord
open FuchsiaBlocks
open FuchsiaCost
open FuchsiaMultiply
open FuchsiaCount
theorem totalPrice (h : Double A) (v : Bool) (j : Nat) (B : Box n) :
    leak*((2:Rat)^j*(demand v j B A:Rat))≤2*(room v B:Rat) := by
  rw [demand,asRat,←SorrelSum.scale]
  apply Rat.le_trans _ (funds h v B)
  exact Rat.mul_le_mul_of_nonneg_left
    (SorrelSum.mono (fun C _ => onePair v j B C))
    (Rat.le_of_lt SorrelStep.positive)

end Ternary.FuchsiaLedger
