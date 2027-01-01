import Ternary.FuchsiaTransferMark

/-! An explicit distance gap on the ordinary cube. -/
namespace Ternary.FuchsiaDistance
open Cycle Lift
set_option maxHeartbeats 17800000
set_option maxRecDepth 17806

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
def Far (j : Nat) (B C : Box n) :=
  n≤4*pairs B ∧ K*j≤pairs B ∧
  P*pairs B+3*P*loss B C≤2*P*distance B C+pairs B

theorem owner (p : Far j B C) : Large false j B C := by
  unfold Large earn spend
  simp only [opt,Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.add_zero]
  unfold Far at p
  omega

end Ternary.FuchsiaDistance
