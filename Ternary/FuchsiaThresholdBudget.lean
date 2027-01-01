import Ternary.FuchsiaSelectLoss

/-! The full list of reference occurrences. -/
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
def pile (v : Bool) (j : Nat) (A : List (Box n)) (x : Window n) :=
  total A (fun B => ticket v j A B x)

theorem count (v : Bool) (j : Nat) (A : List (Box n)) :
    census 1 1 (pile v j A)=total A (fun B => demand v j B A) := by
  unfold pile
  rw [census_total]
  simp only [integrate]

end Ternary.FuchsiaThreshold
