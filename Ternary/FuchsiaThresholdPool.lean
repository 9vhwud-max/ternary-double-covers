import Ternary.FuchsiaThresholdBudget

/-! All paying pairs in either view. -/
namespace Ternary.FuchsiaThreshold
open Cycle Lift
set_option maxHeartbeats 17740000
set_option maxRecDepth 17746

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
open FuchsiaLedger
open FuchsiaLocal
open FuchsiaSelect
theorem pool (h : Double A) (v : Bool) (j : Nat) (L : List (Box n)) :
    low*2^j*total L (fun B => demand v j B A) ≤ high*total L (room v) := by
  induction L with
  | nil => simp
  | cons B L ih =>
    rw [total_cons,total_cons,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (ordered h v j B) ih

end Ternary.FuchsiaThreshold
