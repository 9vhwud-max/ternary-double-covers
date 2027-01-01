import Ternary.FuchsiaTransferTrit

/-! The same global test over the window cube. -/
namespace Ternary.FuchsiaTransfer
open Cycle Lift
set_option maxHeartbeats 17790000
set_option maxRecDepth 17796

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
open FuchsiaSample
open FuchsiaPortal
open FuchsiaExact
open FuchsiaPhysical
def CoMarks (A : List (Box n)) (R : Box n → Box n → Prop) (x : Window n) :=
  ∃ B∈A, ∃ C∈A, vol x B=1 ∧ vol x C=1 ∧ R B C

theorem markTest (h : Double A) (j : Nat) (R : Box n → Box n → Prop)
    (t : ∀ B C, R B C → Large true j B C) :
    low*2^j*census 1 1 (fun x => flag (CoMarks A R x))≤high*(A.length*2^n) := by
  apply markedSites h
  rintro x ⟨B,u,C,w,b,c,r⟩
  refine ⟨B,u,?_,C,w,?_,t B C r⟩
  · simp only [marked,b,ite_true]
  · simp only [marked,c,ite_true]

end Ternary.FuchsiaTransfer
