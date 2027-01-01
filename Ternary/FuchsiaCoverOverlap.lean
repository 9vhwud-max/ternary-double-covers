import Ternary.FuchsiaEscapeActive

/-! A normalized integer bound with constant three. -/
namespace Ternary.FuchsiaCover
open Cycle Lift
set_option maxHeartbeats 17860000
set_option maxRecDepth 17866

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
open FuchsiaTransfer
open FuchsiaSymmetry
open FuchsiaRadius
open FuchsiaConflict
open FuchsiaDensity
open FuchsiaEscape
theorem exceptional (h : Double A) :
    2^level n*census 1 1 (fun x => flag (¬Simultaneous A x))≤3*(A.length*2^n) := by
  have e (x : Window n) : (¬Simultaneous A x)=Failure A x := by
    rw [geometry]
    apply propext
    exact ⟨Classical.byContradiction,fun p g => g p⟩
  simp only [e]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<low)
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.le_trans (joint h) (Nat.mul_le_mul_right _ (by decide))

end Ternary.FuchsiaCover
