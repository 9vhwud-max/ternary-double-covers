import Ternary.FuchsiaDensityMerge

/-! An exponential exceptional set with no multiplicity cap. -/
namespace Ternary.FuchsiaDensity
open Cycle Lift
set_option maxHeartbeats 17840000
set_option maxRecDepth 17846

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
def Failure (A : List (Box n)) := CoMarks A (Either Strained)

theorem joint (h : Double A) :
    low*2^level n*census 1 1 (fun x => flag (Failure A x))≤high*(A.length*2^n) := by
  rw [Failure,exchange]
  exact markTest h _ _ (fun _ _ => toTest)

end Ternary.FuchsiaDensity
