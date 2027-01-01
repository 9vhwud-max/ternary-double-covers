import Ternary.FuchsiaSampleRecord

/-! A common bound for any event covered by paying pairs. -/
namespace Ternary.FuchsiaSample
open Cycle Lift
set_option maxHeartbeats 17750000
set_option maxRecDepth 17756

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
open FuchsiaThreshold
theorem cover (h : Double A) (v : Bool) (j : Nat) (D : Window n → Prop)
    (p : ∀ x, D x → Detected v j A x) :
    low*2^j*census 1 1 (fun x => flag (D x)) ≤ high*total A (room v) := by
  apply Nat.le_trans _ (pool h v j A)
  apply Nat.mul_le_mul_left
  rw [←FuchsiaThreshold.count]
  exact census_mono _ _ (fun x => paidFlag fun e => receipt (p x e))

end Ternary.FuchsiaSample
