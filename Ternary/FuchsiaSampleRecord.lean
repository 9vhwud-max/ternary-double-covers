import Ternary.FuchsiaThresholdPool

/-! A paid partner anywhere in the actual list. -/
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
def Detected (v : Bool) (j : Nat) (A : List (Box n)) (x : Window n) :=
  ∃ B∈A, Marked v j A B x

theorem receipt {x : Window n} (r : Detected v j A x) : 1≤pile v j A x := by
  obtain ⟨B,t,p,C,g,q,l⟩ := r
  exact Nat.le_trans (chargeAt g l p q) (part (fun b => ticket v j A b x) t)

end Ternary.FuchsiaSample
